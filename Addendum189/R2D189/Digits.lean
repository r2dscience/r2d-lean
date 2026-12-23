import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Addendum 189. Common prefixes and the logarithmic scale

At position `i`, a prefix of length `k + 1` contributes once precisely when
`i ≤ k`. The prefix formula counts pairs of copies sharing a position.
The scale theorem takes local additivity and the value on a whole period
as explicit hypotheses. No arithmetic model or geometry is assumed here.
-/

noncomputable section

namespace R2D189.Digits

open Finset

/-- Read the first k entries of a word of length n. Position zero is the low digit. -/
def readPrefix {n k p : ℕ} (h : k ≤ n) (x : Fin n → Fin p) : Fin k → Fin p :=
  fun i => x (Fin.castLE h i)

theorem shorter {n k l p : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k ≤ l) :
    Function.FactorsThrough (readPrefix (p := p) hk) (readPrefix hl) := by
  intro a b eq
  funext i
  exact congrFun eq (Fin.castLE hkl i)

/-- A reading is determined by each of two prefixes if and only if it
is determined by the shorter one. -/
theorem commonReading {n k l p : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    {α : Type*} (Y : (Fin n → Fin p) → α) :
    (Function.FactorsThrough Y (readPrefix hk) ∧ Function.FactorsThrough Y (readPrefix hl)) ↔
      Function.FactorsThrough Y (readPrefix (min_le_of_left_le (b := l) hk)) := by
  constructor
  · intro h
    rcases le_total k l with hkl | hlk
    · exact fun _ _ eq => h.1 (shorter hk _ (le_min le_rfl hkl) eq)
    · exact fun _ _ eq => h.2 (shorter hl _ (le_min hlk le_rfl) eq)
  · intro h
    exact ⟨fun _ _ eq => h (shorter _ hk (min_le_left k l) eq),
      fun _ _ eq => h (shorter _ hl (min_le_right k l) eq)⟩

theorem prefix_surjective {n k p : ℕ} (hk : k ≤ n) (hp : 0 < p) :
    Function.Surjective (readPrefix (p := p) hk) := by
  intro y
  refine ⟨fun i => if h : i.val < k then y ⟨i.val, h⟩ else ⟨0, hp⟩, ?_⟩
  funext i
  simp [readPrefix]

/-- All p to the minimum power common readings occur. -/
theorem commonCount {n k l p : ℕ} (hk : k ≤ n) (_hl : l ≤ n) (hp : 0 < p) :
    (univ.image (readPrefix (p := p) (min_le_of_left_le (b := l) hk))).card = p ^ min k l := by
  rw [image_univ_of_surjective (prefix_surjective _ hp), card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The pair of prefixes has a different count. Every possible longer
prefix determines one compatible pair, and every pair determines that prefix. -/
theorem jointCount {n k l p : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hp : 0 < p) :
    (univ.image (fun x : Fin n → Fin p => (readPrefix hk x, readPrefix hl x))).card =
      p ^ max k l := by
  let g := fun w : Fin (max k l) → Fin p =>
    (readPrefix (le_max_left k l) w, readPrefix (le_max_right k l) w)
  have hg : Function.Injective g := by
    intro x y h
    funext i
    have lt := i.isLt
    rcases lt_max_iff.mp lt with hi | hi
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  have h : (fun x : Fin n → Fin p => (readPrefix hk x, readPrefix hl x)) =
      g ∘ readPrefix (max_le hk hl) := rfl
  rw [h, ← image_image, image_univ_of_surjective (prefix_surjective _ hp),
    card_image_of_injective _ hg, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Position `i` belongs to the prefix of length `k + 1`. -/
def memberWeight (i k : ℕ) : ℝ := if i ≤ k then 1 else 0

/-- Common positions of a pair of prefixes. Indices start at zero. -/
theorem sharedPositions {n k l : ℕ} (hk : k < n) (_hl : l < n) :
    (∑ i ∈ range n, memberWeight i k * memberWeight i l) =
      (↑(min (k+1) (l+1)) : ℝ) := by
  have h : (range n).filter (fun i => i ≤ k ∧ i ≤ l) =
      range (min (k+1) (l+1)) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ i ∈ range n, if i ≤ k ∧ i ≤ l then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h₁ : i ≤ k <;> by_cases h₂ : i ≤ l <;> simp [memberWeight, h₁, h₂]
    _ = _ := by rw [← sum_filter, h]; simp

/-- The number of copies of the prefix with final index `k`. -/
def copies (a : ℕ → ℝ) (k : ℕ) : ℝ := a k - a (k+1)

theorem copies_nonnegative {a : ℕ → ℝ} (ha : Antitone a) (k : ℕ) :
    0 ≤ copies a k := sub_nonneg.mpr (ha (Nat.le_succ k))

/-- All copies that contain a given position recover its weight. -/
theorem recoverWeight (a : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    (∑ k ∈ range n, copies a k * memberWeight i k) = a i - a n := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    simp [h]
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [sum_range_succ, ih h]
      simp only [copies, memberWeight, if_pos h, mul_one]
      ring
    · have eq : i = n + 1 := by omega
      rw [eq, sub_self]
      apply sum_eq_zero
      intro k hk
      have lt := mem_range.mp hk
      simp [memberWeight, not_le.mpr lt]

/-- Pair every labeled copy of a prefix on one side with each copy on the other. -/
def prefixPairs (n : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range n, ∑ l ∈ range n, copies a k * copies b l * (↑(min (k+1) (l+1)) : ℝ)

/-- Recount the same pairs by their common positions. The algebra also
works for real weights and does not need monotonicity. -/
theorem prefix_identity {n : ℕ} {a b : ℕ → ℝ} (ha : a n = 0) (hb : b n = 0) :
    prefixPairs n a b = ∑ i ∈ range n, a i * b i := by
  let f := fun (i k l : ℕ) =>
    (copies a k * memberWeight i k) * (copies b l * memberWeight i l)
  calc
    _ = ∑ k ∈ range n, ∑ l ∈ range n, ∑ i ∈ range n, f i k l := by
      unfold prefixPairs
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro l hl
      rw [← sharedPositions (mem_range.mp hk) (mem_range.mp hl), mul_sum]
      apply sum_congr rfl
      intro i _
      unfold f
      ring
    _ = ∑ k ∈ range n, ∑ i ∈ range n, ∑ l ∈ range n, f i k l := by
      apply sum_congr rfl
      intro k _
      exact sum_comm
    _ = ∑ i ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n, f i k l := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have le := (mem_range.mp hi).le
      have A := recoverWeight a le
      have B := recoverWeight b le
      rw [ha, sub_zero] at A
      rw [hb, sub_zero] at B
      rw [← A, ← B, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]

/-- Setting the two profiles equal gives the quadratic reading. -/
theorem selfPair {n : ℕ} {a : ℕ → ℝ} (ha : a n = 0) :
    prefixPairs n a a = ∑ i ∈ range n, a i ^ 2 := by
  simp only [prefix_identity ha ha, sq]

/-- Nonnegative, additive and calibrated scores on a bounded additive scale. -/
structure AdditiveScale (T : ℝ) (f : ℝ → ℝ) : Prop where
  positive : 0 < T
  calibrated : f T = T
  nonneg : ∀ x, 0 ≤ x → x ≤ T → 0 ≤ f x
  split : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ T → f (x + y) = f x + f y

namespace AdditiveScale

variable {T : ℝ} {f : ℝ → ℝ} (h : AdditiveScale T f)

include h

/-- Subdivide into equal units without leaving the given interval. -/
theorem repeatUnit {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : (n : ℝ) * u ≤ T) :
    f ((n : ℝ) * u) = (n : ℝ) * f u := by
  induction n with
  | zero =>
    have hzero := h.split 0 0 le_rfl le_rfl (by simpa using h.positive.le)
    simp only [Nat.cast_zero, zero_mul]
    rw [zero_add] at hzero
    linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    rw [Nat.cast_succ, add_mul, one_mul,
      h.split _ _ (mul_nonneg (Nat.cast_nonneg _) hu) hu hn, ih (by linarith)]
    ring

/-- Use equal subintervals shorter than any prescribed positive error.
There is no independent continuity assumption on the scale score. -/
theorem unique {x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) : f x = x := by
  have estimate : ∀ ε : ℝ, 0 < ε → f x - x < ε ∧ x - f x < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (T / ε)
    have hn' := lt_trans (div_pos h.positive hε) hn
    have hn1 : (1 : ℝ) ≤ n := by
      have hn0 : 0 < n := by exact_mod_cast hn'
      exact_mod_cast (Nat.succ_le_of_lt hn0)
    let u := T / n
    have hu : 0 < u := div_pos h.positive hn'
    have hut : u ≤ T := div_le_self h.positive.le hn1
    have hus : u < ε := (div_lt_iff₀ hn').mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hn)
    have hun : (n : ℝ) * u = T := mul_div_cancel₀ _ hn'.ne'
    have fu : f u = u := by
      apply mul_left_cancel₀ hn'.ne'
      rw [← h.repeatUnit hu.le n hun.le, hun, h.calibrated]
    let k : ℕ := ⌊x / u⌋₊
    have hk : (k : ℝ) * u ≤ x := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hx hu.le))
    have hk' : x < ((k : ℝ) + 1) * u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
    have hgrid := h.repeatUnit hu.le k (hk.trans hxT)
    rw [fu] at hgrid
    let r := x - k * u
    have hr : 0 ≤ r := sub_nonneg.mpr hk
    have hru : r ≤ u := by unfold r; linarith
    have hr0 := h.nonneg r hr (hru.trans hut)
    have hr1 := h.nonneg (u-r) (sub_nonneg.mpr hru) (by linarith)
    have hr2 := h.split r (u-r) hr (sub_nonneg.mpr hru) (by linarith)
    rw [add_sub_cancel, fu] at hr2
    have heq : (k : ℝ) * u + r = x := by unfold r; ring
    have hx' := h.split _ _ (mul_nonneg (Nat.cast_nonneg k) hu.le) hr (heq.le.trans hxT)
    rw [heq, hgrid] at hx'
    constructor <;> linarith
  rcases lt_trichotomy (f x) x with lt | eq | gt
  · exact False.elim (lt_irrefl _ (estimate _ (sub_pos.mpr lt)).2)
  · exact eq
  · exact False.elim (lt_irrefl _ (estimate _ (sub_pos.mpr gt)).1)

end AdditiveScale

/-- The score of an interval depends only on its ratio. It adds on adjacent
intervals inside a period and the full period has the prescribed count. -/
structure RatioScale (p : ℝ) (L : ℝ → ℝ) : Prop where
  large : 1 < p
  calibrated : L p = Real.log p
  nonneg : ∀ r, 1 ≤ r → r ≤ p → 0 ≤ L r
  split : ∀ r s, 1 ≤ r → 1 ≤ s → r * s ≤ p → L (r * s) = L r + L s

theorem RatioScale.logCoordinates {p : ℝ} {L : ℝ → ℝ} (h : RatioScale p L) :
    AdditiveScale (Real.log p) (fun t => L (Real.exp t)) := by
  have he := Real.exp_log (zero_lt_one.trans h.large)
  refine ⟨Real.log_pos h.large, ?_, ?_, ?_⟩
  · simp only [he, h.calibrated]
  · intro x hx hxT
    exact h.nonneg _ (Real.one_le_exp hx) ((Real.exp_le_exp.mpr hxT).trans_eq he)
  · intro x y hx hy hxy
    rw [Real.exp_add]
    apply h.split _ _ (Real.one_le_exp hx) (Real.one_le_exp hy)
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr hxy).trans_eq he

/-- The full logarithmic scale is forced by its local count rules. -/
theorem RatioScale.unique {p : ℝ} {L : ℝ → ℝ} (h : RatioScale p L)
    {r : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) : L r = Real.log r := by
  have pos := zero_lt_one.trans_le hr
  have hl := h.logCoordinates.unique (Real.log_nonneg hr) (Real.log_le_log pos hrp)
  simpa only [Real.exp_log pos] using hl

/-- Pair profiles on each of `m` scale cells separately. There are no
cross-cell contributions. This locality is an explicit choice. -/
def stepScore (n m : ℕ) (L : ℝ → ℝ) (ρ : ℕ → ℝ) (a b : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, prefixPairs n (a j) (b j) * L (ρ j)

/-- Exact digit pairing for a finite subdivision. Each cell has mass
`log (right endpoint / left endpoint)`. -/
theorem step_pairing {n m : ℕ} {p : ℝ} {L : ℝ → ℝ} {ρ : ℕ → ℝ} (h : RatioScale p L)
    (hr : ∀ j ∈ range m, 1 ≤ ρ j ∧ ρ j ≤ p) {a b : ℕ → ℕ → ℝ}
    (ha : ∀ j ∈ range m, a j n = 0) (hb : ∀ j ∈ range m, b j n = 0) :
    stepScore n m L ρ a b =
    ∑ i ∈ range n, ∑ j ∈ range m, a j i * b j i * Real.log (ρ j) := by
  unfold stepScore
  rw [sum_comm (s := range n) (t := range m)]
  apply sum_congr rfl
  intro j hj
  rw [prefix_identity (ha j hj) (hb j hj), h.unique (hr j hj).1 (hr j hj).2, sum_mul]

/-- A calibrated scale exists on every nontrivial period. -/
theorem log_ratioScale {p : ℝ} (hp : 1 < p) : RatioScale p Real.log := by
  refine ⟨hp, rfl, fun _ h _ => Real.log_nonneg h, ?_⟩
  intro r s hr hs _
  exact Real.log_mul (zero_lt_one.trans_le hr).ne' (zero_lt_one.trans_le hs).ne'

/-- The unit digit profile on a full period has squared score equal to
the log count of the entire prefix. -/
theorem uniform_digits (p : ℝ) (n : ℕ) :
    prefixPairs n (fun i => if i < n then 1 else 0)
      (fun i => if i < n then 1 else 0) * Real.log p = Real.log (p ^ n) := by
  have ht : (if n < n then (1 : ℝ) else 0) = 0 := by simp
  rw [prefix_identity (a := fun i => if i < n then 1 else 0)
    (b := fun i => if i < n then 1 else 0) ht ht, Real.log_pow]
  congr 1
  calc
    _ = ∑ _i ∈ range n, (1 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]
    _ = _ := by simp

/-- The two unit digits and the profile counting the lower digit twice
have different scores on the same period. -/
theorem two_profiles (p : ℝ) :
    let a := fun i : ℕ => if i < 2 then (1 : ℝ) else 0
    let b := fun i : ℕ => if i = 0 then (2 : ℝ) else a i
    prefixPairs 2 a a * Real.log p = 2 * Real.log p ∧
    prefixPairs 2 b b * Real.log p = 5 * Real.log p := by
  dsimp
  norm_num [prefixPairs, copies, sum_range_succ]

section Integral

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {p : ℝ}

/-- A finite family of disjoint measurable cells. For the scale variable
their masses are the logs of their endpoint ratios. This is precisely the
normalization needed here from the scale measure. -/
structure Cells (μ : Measure S) (p : ℝ) where
  count : ℕ
  region : ℕ → Set S
  ratio : ℕ → ℝ
  bounds : ∀ j ∈ range count, 1 ≤ ratio j ∧ ratio j ≤ p
  measurable : ∀ j, MeasurableSet (region j)
  finite : ∀ j, μ (region j) ≠ ∞
  separate : ∀ j ∈ range count, ∀ k ∈ range count, j ≠ k → Disjoint (region j) (region k)
  mass : ∀ j ∈ range count, μ.real (region j) = Real.log (ratio j)

/-- A digit weight constant on each cell and zero off their union. -/
def Cells.step (C : Cells μ p) (a : ℕ → ℝ) : Lp ℝ 2 μ :=
  ∑ j ∈ range C.count, indicatorConstLp 2 (C.measurable j) (C.finite j) (a j)

theorem indicator_pair {U V : Set S} (hU : MeasurableSet U) (hu : μ U ≠ ∞)
    (hV : MeasurableSet V) (hv : μ V ≠ ∞) (a b : ℝ) :
    ⟪indicatorConstLp 2 hU hu a, indicatorConstLp 2 hV hv b⟫ =
      a * b * μ.real (U ∩ V) := by
  have eq : (∫ x in U, indicatorConstLp 2 hV hv b x ∂μ) =
      ∫ x in U, V.indicator (fun _ => b) x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn)
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral, eq, setIntegral_indicator hV,
    setIntegral_const, smul_eq_mul, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

/-- Locality in scale is orthogonality for indicators of disjoint regions. -/
theorem Cells.step_pair (C : Cells μ p) (a b : ℕ → ℝ) :
    ⟪C.step a, C.step b⟫ =
      ∑ j ∈ range C.count, a j * b j * Real.log (C.ratio j) := by
  unfold step
  rw [sum_inner]
  apply sum_congr rfl
  intro j hj
  rw [inner_sum, sum_eq_single_of_mem j hj]
  · rw [indicator_pair, Set.inter_self, C.mass j hj]
  · intro k hk hne
    rw [indicator_pair, Set.disjoint_iff_inter_eq_empty.mp (C.separate j hj k hk hne.symm),
      measureReal_empty, mul_zero]

/-- The discrete count is the sum of the L² pairings of the actual
step weights, one for each digit. -/
theorem step_as_inner {L : ℝ → ℝ} (h : RatioScale p L) (C : Cells μ p)
    {n : ℕ} {a b : ℕ → ℕ → ℝ} (ha : ∀ j ∈ range C.count, a j n = 0)
    (hb : ∀ j ∈ range C.count, b j n = 0) :
    stepScore n C.count L C.ratio a b =
      ∑ i ∈ range n, ⟪C.step (fun j => a j i), C.step (fun j => b j i)⟫ := by
  simp only [step_pairing h C.bounds ha hb, Cells.step_pair]

/-- Passing to the limit only requires L² convergence per digit. No
pointwise convergence or uniform bound on the number of cells is needed.
The approximating families and their convergence are explicit inputs. -/
theorem digit_integral_limit {L : ℝ → ℝ} (h : RatioScale p L)
    (C : ℕ → Cells μ p) {n : ℕ} {a b : ℕ → ℕ → ℕ → ℝ}
    (ha : ∀ t, ∀ j ∈ range (C t).count, a t j n = 0)
    (hb : ∀ t, ∀ j ∈ range (C t).count, b t j n = 0)
    {A B : ℕ → Lp ℝ 2 μ}
    (hA : ∀ i ∈ range n, Tendsto (fun t => (C t).step (fun j => a t j i)) atTop (𝓝 (A i)))
    (hB : ∀ i ∈ range n, Tendsto (fun t => (C t).step (fun j => b t j i)) atTop (𝓝 (B i))) :
    Tendsto (fun t => stepScore n (C t).count L (C t).ratio (a t) (b t))
      atTop (𝓝 (∑ i ∈ range n, ∫ x, A i x * B i x ∂μ)) := by
  have eq (t : ℕ) := step_as_inner h (C t) (ha t) (hb t)
  simp_rw [eq]
  apply tendsto_finset_sum
  intro i hi
  have e : ⟪A i, B i⟫ = ∫ x, A i x * B i x ∂μ := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← e]
  exact (hA i hi).inner (hB i hi)


/-- Lebesgue length on log coordinates, transported by exp and restricted
to one period. Its mass on (a,b] inside the period is log(b/a). -/
def logPeriod (s p : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).map Real.exp).restrict (Set.Ioc s (p*s))

theorem logPeriod_mass {s a b : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hab : a ≤ b)
    (hb : b ≤ p*s) :
    logPeriod s p (Set.Ioc a b) = ENNReal.ofReal (Real.log (b/a)) := by
  have ha := hs.trans_le hsa
  have hb' := ha.trans_le hab
  have hpre : Real.exp ⁻¹' Set.Ioc a b = Set.Ioc (Real.log a) (Real.log b) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Real.log_lt_iff_lt_exp ha,
      Real.le_log_iff_exp_le hb']
  rw [logPeriod, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc hsa hb),
    Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioc, hpre,
    Real.volume_Ioc, Real.log_div hb'.ne' ha.ne']

theorem logPeriod_full {s : ℝ} (hs : 0 < s) (hp : 1 < p) :
    (logPeriod s p).real (Set.Ioc s (p*s)) = Real.log p := by
  have bound : s ≤ p*s := by simpa using (mul_le_mul_of_nonneg_right hp.le hs.le)
  rw [Measure.real, logPeriod_mass hs le_rfl bound le_rfl, mul_div_cancel_right₀ p hs.ne',
    ENNReal.toReal_ofReal (Real.log_nonneg hp.le)]

/-- Successive real cut points in one period give the disjoint cells
required in the L² theorem. Extend the list of cuts by repeating its
final point. Equal consecutive cuts give empty cells. -/
def intervalCells {s : ℝ} (hs : 0 < s) (m : ℕ) (x : ℕ → ℝ)
    (hx : Monotone x) (hx0 : x 0 = s) (hx1 : ∀ j, x j ≤ p*s) : Cells (logPeriod s p) p := by
  have low (j : ℕ) : s ≤ x j := hx0 ▸ hx (Nat.zero_le j)
  have pos (j : ℕ) : 0 < x j := hs.trans_le (low j)
  have right (j : ℕ) := hx (Nat.le_succ j)
  have rat (j : ℕ) : 1 ≤ x (j+1) / x j := (one_le_div (pos j)).mpr (right j)
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left ((pos 0).le.trans (hx1 0)) hs
  have dis (j k : ℕ) (hjk : j < k) :
      Disjoint (Set.Ioc (x j) (x (j+1))) (Set.Ioc (x k) (x (k+1))) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact (not_lt.mpr (hy.2.trans (hx hjk))) hy'.1
  refine ⟨m, fun j => Set.Ioc (x j) (x (j+1)), fun j => x (j+1) / x j, ?_,
    fun _ => measurableSet_Ioc, ?_, ?_, ?_⟩
  · intro j _
    exact ⟨rat j, (div_le_iff₀ (pos j)).mpr
      ((hx1 _).trans (mul_le_mul_of_nonneg_left (low j) hp))⟩
  · intro j
    rw [logPeriod_mass hs (low j) (right j) (hx1 _)]
    exact ENNReal.ofReal_ne_top
  · intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with hj | hk
    · exact dis j k hj
    · exact (dis k j hk).symm
  · intro j _
    rw [Measure.real, logPeriod_mass hs (low j) (right j) (hx1 _),
      ENNReal.toReal_ofReal (Real.log_nonneg (rat j))]

/-- In particular, use the actual log-scale measure on a positive period.
The hypotheses describe a common sequence of cuts on which the two
step profiles converge in L², separately at each of the n digits. -/
theorem period_limit {s : ℝ} (hs : 0 < s) {L : ℝ → ℝ} (h : RatioScale p L)
    (m : ℕ → ℕ) (x : ℕ → ℕ → ℝ) (hx : ∀ t, Monotone (x t))
    (hx0 : ∀ t, x t 0 = s) (hx1 : ∀ t j, x t j ≤ p*s)
    {n : ℕ} {a b : ℕ → ℕ → ℕ → ℝ}
    (ha : ∀ t, ∀ j ∈ range (m t), a t j n = 0)
    (hb : ∀ t, ∀ j ∈ range (m t), b t j n = 0)
    {A B : ℕ → Lp ℝ 2 (logPeriod s p)}
    (hA : ∀ i ∈ range n, Tendsto (fun t =>
      (intervalCells hs (m t) (x t) (hx t) (hx0 t) (hx1 t)).step (fun j => a t j i))
      atTop (𝓝 (A i)))
    (hB : ∀ i ∈ range n, Tendsto (fun t =>
      (intervalCells hs (m t) (x t) (hx t) (hx0 t) (hx1 t)).step (fun j => b t j i))
      atTop (𝓝 (B i))) :
    Tendsto (fun t => stepScore n (m t) L (fun j => x t (j+1) / x t j) (a t) (b t))
      atTop (𝓝 (∑ i ∈ range n, ∫ u, A i u * B i u ∂logPeriod s p)) :=
  digit_integral_limit h (fun t => intervalCells hs (m t) (x t) (hx t) (hx0 t) (hx1 t))
    (a := a) (b := b) (A := A) (B := B) ha hb hA hB

end Integral

end R2D189.Digits
