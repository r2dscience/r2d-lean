import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Addendum 204. Cross projections and the resolution of a count

The two factors compared here use their own measures. The second retention
from C to A scales the count again. To prove surjectivity we minimize the
count of the residual in a closed coset of the range. The proof uses compact
sublevels and does not need a metric, a scalar multiplication or a dimension.
-/

namespace R2D204.Contraction

open Set Filter Topology

section Compactness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- A fixed positive scale between the two measures sends closed sets to
closed sets, provided the source has compact sublevels. -/
theorem scaled_isClosedMap
    {M : X → ℝ} {N : Y → ℝ} {f : X → Y} {r : ℝ}
    (compact : ∀ c, IsCompact {x | M x ≤ c})
    (hN : Continuous N) (hf : Continuous f)
    (hr : 0 < r) (scale : ∀ x, N (f x) = r * M x) :
    IsClosedMap f := by
  intro s hs
  apply isClosed_iff_nhds.mpr
  intro y hy
  let b := N y + 1
  let K := {x | M x ≤ b / r} ∩ s
  have hK : IsClosed (f '' K) := (((compact _).inter_right hs).image hf).isClosed
  have hlt : {v | N v < b} ∈ 𝓝 y :=
    (isOpen_lt hN continuous_const).mem_nhds (show N y < b by unfold b; linarith)
  suffices y ∈ f '' K by
    obtain ⟨x, hx, hxy⟩ := this
    exact ⟨x, hx.2, hxy⟩
  by_contra h
  obtain ⟨_, ⟨hv, hk⟩, x, hx, rfl⟩ := hy _ (inter_mem hlt (hK.compl_mem_nhds h))
  apply hk
  refine ⟨x, ⟨?_, hx⟩, rfl⟩
  change M x ≤ b / r
  change N (f x) < b at hv
  rw [le_div_iff₀ hr, mul_comm, ← scale x]
  exact hv.le

end Compactness


section Separating

/-- A contribution continuous away from the null mark is continuous there
as well when it lies between zero and the continuous total. -/
theorem continuous_part
    {X : Type*} [TopologicalSpace X] {e : X} {m M : X → ℝ}
    (hM : Continuous M) (zero : M e = 0)
    (bounds : ∀ x, 0 ≤ m x ∧ m x ≤ M x)
    (away : ∀ x, x ≠ e → ContinuousAt m x) : Continuous m := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = e
  · subst x
    have mz : m e = 0 := le_antisymm ((bounds e).2.trans_eq zero) (bounds e).1
    have ht : Tendsto M (𝓝 e) (𝓝 0) := zero ▸ hM.continuousAt (x := e)
    change Tendsto m (𝓝 e) (𝓝 (m e))
    rw [mz]
    exact tendsto_const_nhds.squeeze ht (fun y => (bounds y).1) (fun y => (bounds y).2)
  · exact away x hx

/-- Restriction to any closed factor preserves compact sublevels. -/
theorem restricted_sublevel
    {X : Type*} [TopologicalSpace X] {M : X → ℝ} {A : Set X}
    (compact : ∀ c, IsCompact {x | M x ≤ c}) (closed : IsClosed A)
    (c : ℝ) : IsCompact {a : A | M a ≤ c} :=
  closed.isClosedEmbedding_subtypeVal.isCompact_preimage (compact c)

/-- The two nonnegative contributions bound one another on a joint sublevel. -/
theorem sum_sublevel
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → ℝ} {g : B → ℝ}
    (compactA : ∀ c, IsCompact {x | f x ≤ c})
    (compactB : ∀ c, IsCompact {x | g x ≤ c})
    (hf : Continuous f) (hg : Continuous g)
    (nf : ∀ a, 0 ≤ f a) (ng : ∀ b, 0 ≤ g b)
    (c : ℝ) : IsCompact {p : A × B | f p.1 + g p.2 ≤ c} := by
  refine ((compactA c).prod (compactB c)).of_isClosed_subset
    (isClosed_le ((hf.comp continuous_fst).add (hg.comp continuous_snd)) continuous_const) ?_
  intro p hp
  change f p.1 + g p.2 ≤ c at hp
  exact ⟨(le_add_of_nonneg_right (ng _)).trans hp,
    (le_add_of_nonneg_left (nf _)).trans hp⟩

/-- In a direct product the separate projections are continuous. The only
operation assumed continuous here is composition of complete marks. -/
theorem continuous_projections
    {G : Type*} [Add G] [TopologicalSpace G] [ContinuousAdd G] [T2Space G]
    {A B : Set G} (closedA : IsClosed A) (closedB : IsClosed B)
    {M : G → ℝ} (compact : ∀ c, IsCompact {x | M x ≤ c})
    (hM : Continuous M) (nonneg : ∀ x, 0 ≤ M x)
    (e : (A × B) ≃ G) (join : ∀ p, e p = (p.1 : G) + (p.2 : G))
    (count : ∀ p, M (e p) = M p.1 + M p.2) :
    Continuous (fun x => (e.symm x).1) ∧ Continuous (fun x => (e.symm x).2) := by
  have he : Continuous e := by
    rw [show (e : A × B → G) = fun p => (p.1 : G) + (p.2 : G) from funext join]
    exact (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have hk : ∀ c, IsCompact {p : A × B | M p.1 + M p.2 ≤ c} :=
    sum_sublevel (restricted_sublevel compact closedA) (restricted_sublevel compact closedB)
      (hM.comp continuous_subtype_val) (hM.comp continuous_subtype_val)
      (fun a => nonneg a) (fun b => nonneg b)
  have hc : IsClosedMap e :=
    scaled_isClosedMap hk hM he zero_lt_one (fun p => by
      rw [one_mul, count])
  have hi : Continuous e.symm := (e.toHomeomorphOfContinuousClosed he hc).continuous_symm
  exact ⟨continuous_fst.comp hi, continuous_snd.comp hi⟩

end Separating

section Retention

variable {A : Type*} [AddCommGroup A]

/-- A nonzero mark loses a strictly positive share to its complement. -/
theorem residual_lt {M : A → ℝ} {R : A → A} {r : ℝ}
    (hpos : ∀ a, a ≠ 0 → 0 < M a)
    (hr : 0 < r) (hr' : r < 1)
    (scale : ∀ a, M (R a) = (1 - r)^2 * M a)
    {x : A} (hx : x ≠ 0) : M (R x) < M x := by
  have h : (1 - r) ^ 2 < 1 := by nlinarith
  rw [scale]
  exact (mul_lt_mul_of_pos_right h (hpos x hx)).trans_eq (one_mul _)

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]

/-- A continuous additive endomorphism with exact positive scaling is onto
if its complementary residual strictly contracts at every nonzero mark. -/
theorem onto_of_residual
    {M : A → ℝ} {T : A →+ A} {R : A → A} {s : ℝ}
    (compact : ∀ c, IsCompact {x | M x ≤ c})
    (hM : Continuous M) (hT : Continuous T)
    (hs : 0 < s) (scale : ∀ a, M (T a) = s * M a)
    (split : ∀ a, T a + R a = a)
    (shrink : ∀ x, x ≠ 0 → M (R x) < M x) :
    Function.Surjective T := by
  intro a
  have closed : IsClosed (Set.range T) :=
    (scaled_isClosedMap compact hM hT hs scale).isClosed_range
  let K := {x | M x ≤ M a} ∩ {x | a - x ∈ Set.range T}
  have hK : IsCompact K := (compact _).inter_right
    (closed.preimage (continuous_const.sub continuous_id))
  have mem : a ∈ K := ⟨show M a ≤ M a from le_rfl, 0, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨a, mem⟩ hM.continuousOn
  have hz : x = 0 := by
    by_contra hn
    have smaller := shrink x hn
    have hnew : R x ∈ K := by
      obtain ⟨y, hy⟩ := hx.2
      refine ⟨smaller.le.trans hx.1, y + x, ?_⟩
      rw [map_add, hy]
      calc
        a - x + T x = a - x + (x - R x) := by rw [← eq_sub_of_add_eq (split x)]
        _ = a - R x := sub_add_sub_cancel _ _ _
    exact (not_le_of_gt smaller) (hmin hnew)
  have h := hx.2
  change a - x ∈ Set.range T at h
  rw [hz, sub_zero] at h
  exact h

end Retention

section Projection

/-- At either reference the second retention applies its fraction
to the already retained count. -/
theorem two_retentions {m n k r : ℝ} (first : n = r * m) (second : k = r * n) :
    k = r ^ 2 * m := by
  rw [second, first, pow_two, mul_assoc]

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- Both positive projections use the same fraction. The composite therefore
retains its square. -/
theorem double_scale
    {M : A → ℝ} {N : C → ℝ} {P : C →+ A} {Q : A →+ C} {r : ℝ}
    (pScale : ∀ c, M (P c) = r * N c) (qScale : ∀ a, N (Q a) = r * M a)
    (a : A) : M ((P.comp Q) a) = r ^ 2 * M a := by
  exact two_retentions (qScale a) (pScale (Q a))

/-- No nonzero input can project to zero under a strictly positive scale. -/
theorem cross_injective
    {M : A → ℝ} {N : C → ℝ} {P : C →+ A} {r : ℝ}
    (zero : M 0 = 0) (pos : ∀ c, c ≠ 0 → 0 < N c)
    (hr : 0 < r) (scale : ∀ c, M (P c) = r * N c) :
    Function.Injective P := by
  refine (injective_iff_map_eq_zero P).mpr ?_
  intro c hc
  by_contra hn
  have h := mul_pos hr (pos c hn)
  rw [← scale c, hc, zero] at h
  exact (lt_irrefl _ h)

variable [TopologicalSpace A] [TopologicalSpace C] [IsTopologicalAddGroup A] [T2Space A]

/-- The cross projection P from C onto A is surjective. Its two-stage
complement R is measured on A. -/
theorem cross_onto
    {M : A → ℝ} {N : C → ℝ} {P : C →+ A} {Q : A →+ C} {R : A → A} {r : ℝ}
    (compact : ∀ c, IsCompact {x | M x ≤ c})
    (hM : Continuous M) (hpos : ∀ a, a ≠ 0 → 0 < M a)
    (hP : Continuous P) (hQ : Continuous Q)
    (hr : 0 < r) (hr' : r < 1)
    (pScale : ∀ c, M (P c) = r * N c) (qScale : ∀ a, N (Q a) = r * M a)
    (split : ∀ a, P (Q a) + R a = a)
    (rest : ∀ a, M (R a) = (1-r)^2 * M a) :
    Function.Surjective P := by
  have onto : Function.Surjective (P.comp Q) :=
    onto_of_residual (R := R) compact hM (hP.comp hQ) (pow_pos hr 2)
      (double_scale pScale qScale) split (fun _ hx => residual_lt hpos hr hr' rest hx)
  intro a
  obtain ⟨x, hx⟩ := onto a
  exact ⟨Q x, hx⟩

/-- With compact sublevels on C as well, the inverse projection is continuous. -/
theorem cross_homeomorph
    {M : A → ℝ} {N : C → ℝ} {P : C →+ A} {Q : A →+ C} {R : A → A} {r : ℝ}
    (compact : ∀ c, IsCompact {x | M x ≤ c})
    (compact' : ∀ c, IsCompact {x | N x ≤ c})
    (hM : Continuous M) (zero : M 0 = 0)
    (hpos : ∀ a, a ≠ 0 → 0 < M a) (hpos' : ∀ c, c ≠ 0 → 0 < N c)
    (hP : Continuous P) (hQ : Continuous Q)
    (hr : 0 < r) (hr' : r < 1)
    (pScale : ∀ c, M (P c) = r * N c) (qScale : ∀ a, N (Q a) = r * M a)
    (split : ∀ a, P (Q a) + R a = a)
    (rest : ∀ a, M (R a) = (1-r)^2 * M a) :
    ∃ e : C ≃ₜ A, ∀ c, e c = P c := by
  have bij : Function.Bijective P := ⟨cross_injective zero hpos' hr pScale,
    cross_onto compact hM hpos hP hQ hr hr' pScale qScale split rest⟩
  let e := Equiv.ofBijective P bij
  exact ⟨Equiv.toHomeomorphOfContinuousClosed e hP
    (scaled_isClosedMap compact' hM hP hr pScale), fun _ => rfl⟩

end Projection

section Order

variable {X : Type*} {M : X → ℝ} {r : ℝ}

/-- Changing the order of the two retentions changes the count on a mark
already fixed by P. -/
theorem reversed_order_lt
    {P Q : X → X} {a : X}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < M a)
    (fixed : P a = a)
    (first : M (Q a) = r * M a)
    (second : M (P (Q a)) = r * M (Q a)) :
    M (P (Q a)) < M (Q (P a)) := by
  rw [fixed, second]
  have hQ : 0 < M (Q a) := first.symm ▸ mul_pos hr ha
  exact (mul_lt_mul_of_pos_right hr' hQ).trans_eq (one_mul _)

/-- Two such retentions cannot be commuting set restrictions. -/
theorem not_commute
    {P Q : X → X} {a : X}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < M a)
    (fixed : P a = a)
    (first : M (Q a) = r * M a)
    (second : M (P (Q a)) = r * M (Q a)) :
    ¬ Function.Commute P Q := by
  intro commute
  have h := reversed_order_lt hr hr' ha fixed first second
  rw [commute a] at h
  exact (lt_irrefl _ h)

/-- The count along exact repeated retention is geometric. -/
theorem geometric_count
    {x : ℕ → X}
    (step : ∀ i, M (x (i+1)) = r * M (x i)) (n : ℕ) :
    M (x n) = r ^ n * M (x 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, pow_succ', mul_assoc]

/-- A fixed finite space cannot support an unlimited sequence of nonzero
alternating retentions with a common ratio strictly between zero and one. -/
theorem infinite_of_retention
    {x : ℕ → X} (hr : 0 < r) (hr' : r < 1) (h0 : 0 < M (x 0))
    (step : ∀ i, M (x (i+1)) = r * M (x i)) :
    Infinite X := by
  have dec : StrictAnti (M ∘ x) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have pos : 0 < M (x i) := by
      rw [geometric_count step i]
      exact mul_pos (pow_pos hr i) h0
    change M (x (i+1)) < M (x i)
    rw [step]
    exact (mul_lt_mul_of_pos_right hr' pos).trans_eq (one_mul _)
  exact Infinite.of_injective x (Function.Injective.of_comp dec.injective)

end Order

section IntegerResolution

/-- Prefix of h exact steps in one integer unit, retaining the fraction p/q.
Cross multiplication makes the condition meaningful without rounding. -/
def ExactSteps (p q h : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ i, i < h → q * m (i + 1) = p * m i

variable {p q h : ℕ} {m : ℕ → ℕ}

/-- The boundary terms of any exact prefix agree after scaling. -/
theorem power_balance (steps : ExactSteps p q h m) :
    q ^ h * m h = p ^ h * m 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    calc
      q ^ (h + 1) * m (h + 1) = q ^ h * (q * m (h + 1)) := by rw [pow_succ, mul_assoc]
      _ = q ^ h * (p * m h) := by rw [steps h (Nat.lt_succ_self _)]
      _ = p * (q ^ h * m h) := mul_left_comm _ _ _
      _ = p ^ (h + 1) * m 0 := by rw [prev, pow_succ', mul_assoc]

/-- No fraction in lowest terms can avoid the full denominator power. -/
theorem denominator_dvd (cop : Nat.Coprime p q) (steps : ExactSteps p q h m) :
    q ^ h ∣ m 0 := by
  apply (cop.symm.pow h h).dvd_of_dvd_mul_left
  exact ⟨m h, (power_balance steps).symm⟩

/-- The bound is sharp for integer counts. This construction asserts the
existence of a numerical record, independent of its physical realization. -/
theorem exact_steps_iff {n : ℕ} (cop : Nat.Coprime p q) :
    (∃ m : ℕ → ℕ, m 0 = n ∧ ExactSteps p q h m) ↔ q ^ h ∣ n := by
  constructor
  · rintro ⟨m, rfl, steps⟩
    exact denominator_dvd cop steps
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => p^i * q^(h-i) * c, by simp, ?_⟩
    intro i hi
    change q * (p^(i+1) * q^(h-(i+1)) * c) = p * (p^i * q^(h-i) * c)
    have hpow : q^(h-i) = q^(h-(i+1)) * q := by
      rw [← pow_succ, show h - (i+1) + 1 = h - i by omega]
    rw [hpow, pow_succ]
    ring

/-- The first positive initial size supporting h exact integer halvings is 2^h. -/
theorem exact_halvings_iff {n : ℕ} :
    (∃ m : ℕ → ℕ, m 0 = n ∧ ExactSteps 1 2 h m) ↔ 2 ^ h ∣ n :=
  exact_steps_iff (Nat.coprime_one_left _)

end IntegerResolution

end R2D204.Contraction

