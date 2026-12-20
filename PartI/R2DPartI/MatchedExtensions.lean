import R2DPartI.PreservedExpression
import R2DPartI.Inherited

/-!
# When compatible exchanges imply the occupied ratio

The enclosure specifies a table of admissible incidences between configurations
and tagged extensions. The exchange tests concern the whole table. Each move
must preserve compatibility simultaneously for every configuration and tag.

Class-preserving changes of configuration and exchanges among extensions have
different jobs. The former stabilize occupied counts. The latter control how
many configurations express one extension. Cross-class exchange here is a
comparison of completions. It does not identify the two physical classes.

For disconnected exchanges there is an exact test on the class composition
of the components. Necessity quantifies over all component-constant completion
profiles, which may be more than the profiles of a particular enclosure.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.MatchedExtensions
open EnclosingCover PreservedExpression Finset
open scoped Classical

variable {R X Y M : Type} {N m : ℕ}

/-- An exchange of whole configurations respects both class labels. -/
def Rows (f : R → X → Bool) (g : R → Y → Bool) (r s : R) : Prop :=
  ∃ (σ : Equiv.Perm R) (u : Equiv.Perm X) (v : Equiv.Perm Y),
    σ r = s ∧ (∀ t x, f (σ t) (u x) = f t x) ∧ (∀ t y, g (σ t) (v y) = g t y)

/-- The complete incidence table, with labels from both classes. -/
def seen (f : R → X → Bool) (g : R → Y → Bool) (r : R) : X ⊕ Y → Bool :=
  Sum.elim (f r) (g r)

/-- A simultaneous permutation of rows and columns. -/
def Exchange {Z : Type} (h : R → Z → Bool) (x y : Z) : Prop :=
  ∃ (σ : Equiv.Perm R) (τ : Equiv.Perm Z),
    τ x = y ∧ ∀ r z, h (σ r) (τ z) = h r z

/-- Equality propagates through a chosen set of generating moves. -/
theorem along {Z W : Type} {E : Z → Z → Prop} {d : Z → W}
    (edge : ∀ x y, E x y → d x = d y) {x y : Z}
    (path : Relation.EqvGen E x y) : d x = d y := by
  induction path with
  | rel i j e => exact edge i j e
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem incidence_step {Z : Type} [Fintype R] {h : R → Z → Bool} {x y : Z}
    (e : Exchange h x y) : incidence h x = incidence h y := by
  obtain ⟨σ, τ, rfl, lift⟩ := e
  unfold incidence
  rw [← Equiv.sum_comp σ (fun r => if h r (τ x) then (1 : ℕ) else 0)]
  simp only [lift]

variable [Fintype X] [Fintype Y] (a : Comparison R X Y N m)

theorem row_step {r s : R} (e : Rows a.f a.g r s) :
    occupied a.f r = occupied a.f s := by
  obtain ⟨σ, u, v, rfl, lift, _⟩ := e
  unfold occupied
  rw [← Equiv.sum_comp u (fun x => if a.f (σ r) x then (1 : ℕ) else 0)]
  simp only [lift]

/-- Only one class needs to be counted because every row has N places. -/
theorem preserved {D : R → R → Prop} (steps : ∀ r s, D r s → Rows a.f a.g r s)
    (paths : ∀ r s, Relation.EqvGen D r s) : Preserves a := by
  have st : Stable a.f := fun r s =>
    along (d := occupied a.f) (fun _ _ e => row_step a (steps _ _ e)) (paths r s)
  apply (identifiable a).mpr
  refine ⟨st, fun r s => ?_⟩
  have := a.total r
  have := a.total s
  have := st r s
  omega

variable [Fintype R]
variable {E : X ⊕ Y → X ⊕ Y → Prop}

theorem paired (lifts : ∀ z w, E z w → Exchange (seen a.f a.g) z w)
    {z w : X ⊕ Y} (path : Relation.EqvGen E z w) :
    incidence (seen a.f a.g) z = incidence (seen a.f a.g) w :=
  along (fun _ _ h => incidence_step (lifts _ _ h)) path

/-- Connected exchanges force a common count, including across the classes. -/
theorem common [Nonempty X] (lifts : ∀ z w, E z w → Exchange (seen a.f a.g) z w)
    (paths : ∀ z w, Relation.EqvGen E z w) (r : R) :
    ∃ n, 0 < n ∧ Regular a.f n ∧ Regular a.g n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let n := incidence a.f x
  have f : Regular a.f n := fun u => paired a lifts (paths (.inl u) (.inl x))
  have g : Regular a.g n := fun v => paired a lifts (paths (.inr v) (.inl x))
  refine ⟨n, ?_, f, g⟩
  have st : 0 < ∑ z, incidence a.f z := by
    rw [show (∑ z, incidence a.f z) = ∑ s, occupied a.f s from sum_comm]
    exact sum_pos (fun s _ => (PreservedExpression.positive a s).1) ⟨r, mem_univ _⟩
  rw [regular_total f] at st
  exact Nat.pos_of_mul_pos_left st

theorem connected_law [Nonempty X] [Nonempty Y] (i : Data X) (k : Data Y)
    {D : R → R → Prop} (steps : ∀ r s, D r s → Rows a.f a.g r s)
    (rowPaths : ∀ r s, Relation.EqvGen D r s)
    (lifts : ∀ z w, E z w → Exchange (seen a.f a.g) z w)
    (paths : ∀ z w, Relation.EqvGen E z w)
    (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) (r : R) :
    Law a i k r := by
  obtain ⟨_, hn, f, g⟩ := common a lifts paths r
  exact derive a i k (preserved a steps rowPaths) f g hn p1 r

/-! ## Disconnected exchanges

A component label q is supplied with a certificate that tags with the same
label can be connected. Universal balance only tests the composition of each
component. A single fixed table can also balance by cancellation.
-/

def Balanced (d : X ⊕ Y → ℕ) : Prop :=
  (∑ x, d (.inl x)) * Fintype.card Y = (∑ y, d (.inr y)) * Fintype.card X

def Proportions (q : X ⊕ Y → M) : Prop :=
  ∀ t, fiberCount (q ∘ Sum.inl) t * Fintype.card Y =
    fiberCount (q ∘ Sum.inr) t * Fintype.card X

def ConstantOn (q : X ⊕ Y → M) (d : X ⊕ Y → ℕ) : Prop :=
  ∀ z w, q z = q w → d z = d w

variable [Fintype M]

theorem decompose {Z : Type} [Fintype Z] (q : Z → M) (b : M → ℕ) :
    ∑ z, b (q z) = ∑ t, fiberCount q t * b t := by
  simp_rw [← Inherited.push_one, Inherited.push, sum_mul]
  rw [sum_comm (s := (univ : Finset M))]
  simp

theorem from_proportions {q : X ⊕ Y → M} {d : X ⊕ Y → ℕ}
    (mix : Proportions q) (fixed : ConstantOn q d) : Balanced d := by
  let b : M → ℕ := fun t =>
    if e : ∃ z, q z = t then d (Classical.choose e) else 0
  have eq (z : X ⊕ Y) : d z = b (q z) := by
    have h : ∃ u, q u = q z := ⟨z, rfl⟩
    unfold b
    rw [dif_pos h]
    exact fixed _ _ (Classical.choose_spec h).symm
  unfold Balanced
  simp_rw [eq]
  rw [decompose (fun x => q (.inl x)) b, decompose (fun y => q (.inr y)) b, sum_mul, sum_mul]
  apply sum_congr rfl
  intro t _
  have h := mix t
  simp only [Function.comp_def] at h
  rw [mul_right_comm, h, mul_right_comm]

omit [Fintype M] in
/-- It suffices to count one extra completion on each component in turn.
Thus the universal criterion does not rely on any zero incidence. -/
theorem single_increment (q : X ⊕ Y → M) (t : M) :
    Balanced (fun z => 1 + if q z = t then 1 else 0) ↔
    fiberCount (q ∘ Sum.inl) t * Fintype.card Y =
      fiberCount (q ∘ Sum.inr) t * Fintype.card X := by
  unfold Balanced
  rw [sum_add_distrib, sum_add_distrib, ← Inherited.push_one, ← Inherited.push_one]
  simp only [Inherited.push, Function.comp_apply, sum_const, card_univ, smul_eq_mul,
    mul_one, add_mul]
  rw [mul_comm (Fintype.card Y) (Fintype.card X), add_right_inj]

theorem universal_iff (q : X ⊕ Y → M) :
    (∀ d, (∀ z, 0 < d z) → ConstantOn q d → Balanced d) ↔ Proportions q := by
  constructor
  · intro h t
    apply (single_increment q t).mp
    apply h
    · intro z
      omega
    · intro z w e
      simp only [e]
  · exact fun h _ _ fixed => from_proportions h fixed

theorem component_law [Nonempty X] [Nonempty Y] (i : Data X) (k : Data Y)
    (same : Preserves a) (lifts : ∀ z w, E z w → Exchange (seen a.f a.g) z w)
    (q : X ⊕ Y → M) (paths : ∀ z w, q z = q w → Relation.EqvGen E z w)
    (mix : Proportions q) (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) (r : R) :
    Law a i k r := by
  letI : Nonempty R := ⟨r⟩
  have b : Balanced (incidence (seen a.f a.g)) :=
    from_proportions mix (fun z w e => paired a lifts (paths z w e))
  have he : mean a.f = mean a.g := by
    rw [mean, mean, div_eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne'
      (Nat.cast_pos.mpr Fintype.card_pos).ne']
    exact_mod_cast (show (∑ x, incidence a.f x) * Fintype.card Y =
      (∑ y, incidence a.g y) * Fintype.card X from b)
  exact ((characterization a i k p1).mpr ⟨same, he⟩) r


/-! ## Two enclosures with the same six places and calibrated counts

The minority class has three extensions, the majority class six. Grouped
pairs of majority extensions give two per minority extension. Exchange
of the members of each group suffices even with unequal exposure of groups.
Conversely, unrestricted exchanges *within* each class do not suffice.
-/

abbrev B := Fin 3
abbrev A := Fin 3 × Bool

def input (Z : Type) [Fintype Z] [Nonempty Z] : Data Z where
  W := 2
  Θ := Fintype.card Z
  ν := 4
  q := 1
  native := by decide
  possible := Fintype.card_pos
  actual := by decide
  live := one_pos
  bounded := le_rfl
  calibration := by simp

theorem exact_p1 :
    ((input A).ν : ℝ) / (input B).ν = ((input A).W : ℝ) / (input B).W := by
  norm_num [input]

theorem bias_two : bias (input B) (input A) = Real.log 2 := by
  have e := calibrated (input B) (input A) exact_p1
  norm_num [B, A, input] at e ⊢
  exact e.symm

def block : B ⊕ A → Fin 3 := Sum.elim id Prod.fst

def grouped : Comparison (Fin 4) B A 6 2 where
  p _ j := decide (2 ≤ j.val)
  f r x := x.val != r.val % 3
  g r y := y.1.val != r.val % 3
  strict := by decide
  permitted := by decide +kernel
  expressed := by decide +kernel
  total := by decide +kernel

theorem block_proportions : Proportions block := by
  intro t
  have e : (block ∘ Sum.inl) = id := rfl
  have h : (block ∘ Sum.inr) = (Prod.fst : A → Fin 3) := rfl
  rw [e, h, Inherited.singleton_count]
  simp only [fiberCount, Fintype.card_subtype, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  revert t
  decide +kernel

theorem block_exchange (x y : B ⊕ A) (eq : block x = block y) :
    Exchange (seen grouped.f grouped.g) x y := by
  refine ⟨Equiv.refl _, Equiv.swap x y, Equiv.swap_apply_left x y, ?_⟩
  intro r z
  have h (w : B ⊕ A) :
      seen grouped.f grouped.g r w = ((block w).val != r.val % 3) := by
    cases w <;> rfl
  have e : block (Equiv.swap x y z) = block z := by
    by_cases hx : z = x
    · rw [hx, Equiv.swap_apply_left, eq]
    by_cases hy : z = y
    · rw [hy, Equiv.swap_apply_right, eq]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  rw [Equiv.refl_apply, h, h, e]

theorem grouped_law (r : Fin 4) : Law grouped (input B) (input A) r := by
  apply component_law grouped (input B) (input A) _ block_exchange block
    (fun z w e => .rel z w e) block_proportions exact_p1 r
  intro u v d _ _
  rfl

theorem connected_unnecessary :
    (∀ r, Law grouped (input B) (input A) r) ∧
      incidence grouped.f 0 = 2 ∧ incidence grouped.f 1 = 3 ∧
      ¬ (∀ z w, Relation.EqvGen (Exchange (seen grouped.f grouped.g)) z w) := by
  refine ⟨grouped_law, by decide +kernel, by decide +kernel, ?_⟩
  intro paths
  obtain ⟨n, _, f, _⟩ := common grouped (fun _ _ h => h) paths 0
  have e := (f 0).trans (f 1).symm
  exact (by decide +kernel : incidence grouped.f 0 ≠ incidence grouped.f 1) e

/-- Choose one B extension and omit one A extension, independently. -/
def separate : Comparison (B × A) B A 6 2 where
  p _ j := decide (1 ≤ j.val)
  f r x := x == r.1
  g r y := y != r.2
  strict := by decide
  permitted := by decide +kernel
  expressed := by decide +kernel
  total := by decide +kernel

theorem within (u : Equiv.Perm B) (v : Equiv.Perm A) :
    (∀ r x, separate.f (Equiv.prodCongr u v r) (u x) = separate.f r x) ∧
    (∀ r y, separate.g (Equiv.prodCongr u v r) (v y) = separate.g r y) := by
  constructor <;> intro r z
  · apply Bool.eq_iff_iff.mpr
    simp [separate, u.injective.eq_iff]
  · apply Bool.eq_iff_iff.mpr
    simp [separate, v.injective.eq_iff]

theorem all_rows (r s : B × A) : Rows separate.f separate.g r s := by
  let u := Equiv.swap r.1 s.1
  let v := Equiv.swap r.2 s.2
  exact ⟨Equiv.prodCongr u v, u, v, by ext <;> simp [u, v], within u v⟩

theorem contrasts (r : Fin 4) (s : B × A) :
    occupied grouped.f r = 2 ∧ occupied grouped.g r = 4 ∧
    occupied separate.f s = 1 ∧ occupied separate.g s = 5 := by
  revert r s
  decide +kernel

theorem separate_failure (r : B × A) : ¬ Law separate (input B) (input A) r := by
  have st := (identifiable separate).mp (preserved separate
    (fun _ _ _ => all_rows _ _) (D := fun _ _ => True) (fun u v => .rel u v trivial))
  obtain ⟨u,v⟩ := PreservedExpression.positive separate r
  have cf : Regular separate.f 6 := by unfold Regular; decide +kernel
  have cg : Regular separate.g 15 := by unfold Regular; decide +kernel
  rw [Law, p2_iff (input B) (input A) st.1 st.2 r u v exact_p1, regular_mean cf, regular_mean cg]
  norm_num

end R2D.PartI.MatchedExtensions
