import R2D204.Gram
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Addendum 204. Real multiples from a return through the other comparison

Embed each mark by its full list of pairings. Positivity of the Gram form
makes the two return lengths force collinearity. The powers of that contraction
give dense scalar multiples. Compact count sublevels supply the limit points.
A finite subcover of the unit-count level yields finite dimension.
-/

namespace R2D204.Quadratic

variable {A : Type*} [AddCommGroup A]
variable {P : A →+ A →+ ℝ} {f : A → ℝ}

/-- Coordinates against all possible reference marks. -/
noncomputable def coordinates (P : A →+ A →+ ℝ) : A →+ (A → ℝ) where
  toFun x y := P x y
  map_add' x y := by ext z; exact congrArg (fun g : A →+ ℝ => g z) (map_add P x y)
  map_zero' := by ext z; exact congrArg (fun g : A →+ ℝ => g z) (map_zero P)

theorem coords_injective (hd : ∀ x, P x x = f x) (hp : ∀ x, f x = 0 → x = 0) :
    Function.Injective (coordinates P) := by
  rw [injective_iff_map_eq_zero]
  intro x he
  apply hp
  rw [← hd]
  exact congrFun he x

/-- A null formal displacement of two marks has zero pairing with every mark. -/
theorem gram_collinear (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hf : ∀ x, 0 ≤ f x) (a b : A) (r : ℝ)
    (h : P b b - 2 * r * P a b + r ^ 2 * P a a = 0) :
    coordinates P b = r • coordinates P a := by
  funext x
  change P b x = r * P a x
  let d := P b x - r * P a x
  let t := f x + 1
  have z := gram_nonneg hs hd hf ![b,a,x] ![t, -(r*t), -d]
  simp only [gram, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at z
  rw [hs b a, hs x a, hs x b, hd x] at z
  have neg : 0 ≤ -(f x + 2) * d ^ 2 := by
    apply le_trans z
    apply le_of_eq
    dsimp [t, d]
    linear_combination (f x + 1)^2 * h
  have zero : d = 0 := by
    by_contra hne
    exact (not_lt_of_ge neg) (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (by linarith only [hf x])) (sq_pos_of_ne_zero hne))
  exact sub_eq_zero.mp zero

/-- Use equality of the return lengths to recover the signed scalar itself. -/
theorem return_scalar (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hf : ∀ x, 0 ≤ f x) (a b c : A) (r : ℝ)
    (hab : b + c = a) (hb : f b = r ^ 2 * f a) (hc : f c = (1-r)^2 * f a) :
    coordinates P b = r • coordinates P a := by
  apply gram_collinear hs hd hf
  have he : P b c = r * (1-r) * f a := by
    have e : P (b + c) (b + c) = f a := by rw [hab, hd]
    simp only [map_add, AddMonoidHom.add_apply] at e
    rw [hs c b, hd b, hd c, hb, hc] at e
    linarith only [e]
  have hx : P a b = r * f a := by
    conv_lhs => rw [← hab, map_add, AddMonoidHom.add_apply, hs c b, hd, hb, he]
    ring
  rw [hx, hd, hb, hd]
  ring

/-- Scalars attainable on the coordinate line of one fixed mark. -/
noncomputable def scales (P : A →+ A →+ ℝ) (a : A) : AddSubgroup ℝ where
  carrier := {r | ∃ b, coordinates P b = r • coordinates P a}
  zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
  add_mem' := by
    rintro r s ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c, by rw [map_add, hb, hc, add_smul]⟩
  neg_mem' := by
    rintro r ⟨b,hb⟩
    exact ⟨-b, by rw [map_neg, hb, neg_smul]⟩

theorem dense_scales (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) (a : A) :
    Dense (scales P a : Set ℝ) := by
  obtain ⟨r,hr,hu,T,R,hadd,hT,hR⟩ := sp
  have every (n : ℕ) : r^n ∈ scales P a := by
    induction n with
    | zero => exact ⟨a, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨T b, ?_⟩
      rw [return_scalar hs hd hf b (T b) (R b) r (hadd b) (hT b) (hR b),
          hb, smul_smul, pow_succ']
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hu
  exact ⟨r ^ n, every n, pow_pos hr n, hn⟩

theorem count_of_scale (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    {a b : A} {r : ℝ} (h : coordinates P b = r • coordinates P a) :
    f b = r ^ 2 * f a := by
  have he (x : A) : P b x = r * P a x := congrFun h x
  rw [← hd, he, hs a b, he, hd]
  ring

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem continuous_coordinates (hs : ∀ x y, P x y = P y x)
    (hd : ∀ x, P x x = f x) (hc : Continuous f) : Continuous (coordinates P) := by
  apply continuous_pi
  intro i
  change Continuous (fun a => P a i)
  simp_rw [recover_pairing hs hd]
  exact ((hc.comp (continuous_id.add continuous_const)).sub
          (hc.comp (continuous_id.sub continuous_const))).div_const _

/-- On a bounded interval of multipliers the corresponding marks stay
inside a compact count sublevel. Thus the limit of the attainable scalar
multiples is attained by a genuine mark. -/
theorem all_scales (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hc : Continuous f) (hk : ∀ c, IsCompact {x | f x ≤ c})
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) (a : A) (r : ℝ) :
    ∃ b, coordinates P b = r • coordinates P a := by
  let C := r ^ 2 * f a + 1
  let K := coordinates P '' {x | f x ≤ C}
  have kc : IsClosed K := ((hk C).image (continuous_coordinates hs hd hc)).isClosed
  have closed : IsClosed ({s : ℝ | C ≤ s ^ 2 * f a} ∪
      {s : ℝ | s • coordinates P a ∈ K}) := by
    refine (isClosed_le continuous_const ((continuous_id.pow 2).mul continuous_const)).union ?_
    exact kc.preimage (continuous_id.smul continuous_const)
  have sub : (scales P a : Set ℝ) ⊆ {s : ℝ | C ≤ s ^ 2 * f a} ∪
      {s : ℝ | s • coordinates P a ∈ K} := by
    rintro s ⟨b,hb⟩
    rcases le_total C (s^2 * f a) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨b, (count_of_scale hs hd hb).trans_le h, hb⟩
  have ht := closure_minimal sub closed (dense_scales hs hd hf sp a r)
  rcases ht with bad | good
  · change r ^ 2 * f a + 1 ≤ r ^ 2 * f a at bad
    linarith only [bad]
  · obtain ⟨b,_,hb⟩ := good
    exact ⟨b,hb⟩

/-- The range of the comparison coordinates is a real vector space under
pointwise scalar multiplication. -/
noncomputable def realImage (hs : ∀ x y, P x y = P y x)
    (hd : ∀ x, P x x = f x) (hc : Continuous f) (hk : ∀ c, IsCompact {x | f x ≤ c})
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) : Submodule ℝ (A → ℝ) where
  carrier := Set.range (coordinates P)
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨a,rfl⟩
    exact all_scales hs hd hc hk hf sp a r

/-- Compactness of the unit-count marks leaves a finite family of reference
marks which detects every nonzero mark. -/
theorem finite_detection (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hc : Continuous f) (hk : ∀ c, IsCompact {x | f x ≤ c})
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) (hp : ∀ x, f x = 0 → x = 0) :
    ∃ s : Finset A, ∀ a : A, (∀ i ∈ s, P a i = 0) → a = 0 := by
  have compact : IsCompact {x | f x = 1} :=
    (hk 1).of_isClosed_subset (isClosed_eq hc continuous_const)
      (fun _ h => le_of_eq h)
  let U := fun i : A => {a : A | P a i ≠ 0}
  have op (i : A) : IsOpen (U i) := by
    have h : Continuous (fun a => P a i) :=
      (continuous_apply i).comp (continuous_coordinates hs hd hc)
    exact isOpen_ne_fun h continuous_const
  have covered : {x | f x = 1} ⊆ ⋃ i, U i := by
    intro a ha
    refine Set.mem_iUnion.mpr ⟨a,?_⟩
    change P a a ≠ 0
    change f a = 1 at ha
    rw [hd, ha]
    exact one_ne_zero
  obtain ⟨s,hs'⟩ := compact.elim_finite_subcover U op covered
  refine ⟨s, fun a h => ?_⟩
  by_contra hn
  have ha : 0 < f a := lt_of_le_of_ne (hf a) (fun he => hn (hp a he.symm))
  obtain ⟨b,hb⟩ := all_scales hs hd hc hk hf sp a (Real.sqrt (f a)⁻¹)
  have hb₁ : f b = 1 := by
    rw [count_of_scale hs hd hb, Real.sq_sqrt (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  obtain ⟨i,hi,hnz⟩ := Set.mem_iUnion₂.mp (hs' hb₁)
  apply hnz
  have he : P b i = Real.sqrt (f a)⁻¹ * P a i := congrFun hb i
  rw [he, h i hi, mul_zero]

/-- The restriction to the finite detecting family is a linear injection. -/
theorem finite_realImage (hs : ∀ x y, P x y = P y x)
    (hd : ∀ x, P x x = f x) (hc : Continuous f) (hk : ∀ c, IsCompact {x | f x ≤ c})
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) (hp : ∀ x, f x = 0 → x = 0) :
    FiniteDimensional ℝ (realImage hs hd hc hk hf sp) := by
  obtain ⟨s,hdet⟩ := finite_detection hs hd hc hk hf sp hp
  let W := realImage hs hd hc hk hf sp
  let pull : W →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i => v.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective pull
  rw [injective_iff_map_eq_zero]
  rintro ⟨v,hv⟩ he
  change v ∈ Set.range (coordinates P) at hv
  obtain ⟨a,rfl⟩ := hv
  have ha : a = 0 := hdet a (fun i hi => congrFun he ⟨i,hi⟩)
  apply Subtype.ext
  change coordinates P a = 0
  rw [ha, map_zero]

/-- The original additive group is additively equivalent to the derived
finite-dimensional coordinate space. -/
noncomputable def markEquiv (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hc : Continuous f) (hk : ∀ c, IsCompact {x | f x ≤ c})
    (hf : ∀ x, 0 ≤ f x) (sp : Splits f) (hp : ∀ x, f x = 0 → x = 0) :
    A ≃+ realImage hs hd hc hk hf sp :=
  let map : A →+ realImage hs hd hc hk hf sp :=
    { toFun := fun a => ⟨coordinates P a,a,rfl⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_zero' := Subtype.ext (map_zero _) }
  AddEquiv.ofBijective map
    ⟨fun _ _ he => coords_injective hd hp (congrArg Subtype.val he),
      fun v => by
        obtain ⟨a,ha⟩ := (show v.val ∈ Set.range (coordinates P) from v.property)
        exact ⟨a,Subtype.ext ha⟩⟩

end R2D204.Quadratic
