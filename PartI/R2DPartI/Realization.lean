import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Part I, A.4–A.5 • Conditional statements about realization

Each realization postulate below is a predicate. Each use requires a local
hypothesis. A finite count is a natural number, and ratios use real division.
The symbols dS, dP, dR, dτ and dG denote directed log-coordinate differences
or, for dR, the directed retention increment. None is a clock time.

A.4 uses an approximation symbol in P1. This formalization measures the
error in log space and leaves the tolerance to the application.
-/

set_option autoImplicit false

noncomputable section
namespace R2D.PartI.Realization

/-! ## P1 and P2 • Occurrence and occupancy -/

/-- P1 at a specified nonnegative log tolerance. The bound entails ε ≥ 0. -/
def Proportional (dτ dS ε : ℝ) : Prop := |dτ - dS| ≤ ε

/-- The definition of local asymmetry. -/
def asymmetry (dP dR : ℝ) : ℝ := dP - dR

/-- P2, stated for a single readable transition. -/
def BiasedOccupancy (dG dτ dA : ℝ) : Prop := dG = dτ + dA

variable {dG dτ dS dP dR ε : ℝ}

/-- A.5 C1. P2 gives the constrained occupancy relation. -/
theorem constrained_occupancy (h : BiasedOccupancy dG dτ (asymmetry dP dR)) :
    dG = dτ + dP - dR := by
  rw [show dG = dτ + (dP - dR) from h]
  ring

/-- P2 for two transitions with the same occurrence-coordinate difference. -/
theorem fixed_occurrence {g₁ g₂ a₁ a₂ : ℝ}
    (h₁ : BiasedOccupancy g₁ dτ a₁) (h₂ : BiasedOccupancy g₂ dτ a₂) :
    g₂ - g₁ = a₂ - a₁ := by
  unfold BiasedOccupancy at *
  linarith

/-- A.5 C2. The signed occupancy error equals the signed occurrence error.
The enclosing log ratio here is dS + dP by A.3 Theorem 7. -/
theorem occupancy_residual (h : BiasedOccupancy dG dτ (asymmetry dP dR)) :
    dG - (dS + dP - dR) = dτ - dS := by
  rw [constrained_occupancy h]
  ring

theorem occupancy_bound (p₁ : Proportional dτ dS ε)
    (p₂ : BiasedOccupancy dG dτ (asymmetry dP dR)) :
    |dG - (dS + dP - dR)| ≤ ε := by
  rw [occupancy_residual p₂]
  exact p₁

/-- C2 in ordinary ratios. The parameter q is the positive ratio of
compatible enclosing multiplicities and r is the observed occupancy ratio.
The factor exp(±ε) is what P1's log tolerance permits after exponentiation. -/
theorem occupancy_ratio_bounds {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (direction : dS + dP = Real.log q)
    (p₁ : Proportional dτ dS ε)
    (p₂ : BiasedOccupancy (Real.log r) dτ (asymmetry dP dR)) :
    q * Real.exp (-dR) * Real.exp (-ε) ≤ r ∧
      r ≤ q * Real.exp (-dR) * Real.exp ε := by
  have hb := abs_le.mp (occupancy_bound p₁ p₂)
  rw [direction] at hb
  have hexp (z : ℝ) :
      Real.exp (Real.log q - dR + z) = q * Real.exp (-dR) * Real.exp z := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hq]
  rw [← hexp, ← hexp]
  constructor
  · calc
      _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by linarith [hb.1])
      _ = r := Real.exp_log hr
  · calc
      r = Real.exp (Real.log r) := (Real.exp_log hr).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hb.2])

/-- A.5 C3. Equal positive occupancies give dG = 0. A tie between two
candidates does not by itself establish that they are global maxima. -/
theorem mode_exchange (p₂ : BiasedOccupancy 0 dτ (asymmetry dP dR)) :
    asymmetry dP dR = -dτ := by
  unfold BiasedOccupancy at p₂
  linarith

theorem mode_exchange_bound (p₁ : Proportional dτ dS ε)
    (p₂ : BiasedOccupancy 0 dτ (asymmetry dP dR)) :
    |dR - (dS + dP)| ≤ ε := by
  have h := occupancy_bound p₁ p₂
  rwa [zero_sub, neg_sub] at h

/-! ## P3 • Finite counts and occurrence efficiency -/

def factor (i k : ℕ) : ℝ := (i : ℝ) / ((k : ℝ) + 1)

/-- P3 is the proposed identification with a measured directional ratio. -/
def FiniteEfficiency (η : ℝ) (i k : ℕ) : Prop :=
  η = factor i k * factor k i

/-- P3's arithmetic product holds before any realization identification. -/
theorem factor_product (i k : ℕ) :
    factor i k * factor k i =
      ((i : ℝ) * k) / (((i : ℝ) + 1) * ((k : ℝ) + 1)) := by
  unfold factor
  rw [div_mul_div_comm, mul_comm ((k : ℝ) + 1)]

theorem factor_bounds {i k : ℕ} (hi : 0 < i) (hk : 0 < k) :
    0 < factor i k * factor k i ∧ factor i k * factor k i < 1 := by
  rw [factor_product]
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    linarith

theorem efficiency_and_loss {i k : ℕ} {η : ℝ} (hi : 0 < i) (hk : 0 < k)
    (p₃ : FiniteEfficiency η i k) :
    0 < η ∧ η < 1 ∧ 0 < -Real.log η ∧
      -Real.log η = Real.log ((((i : ℝ) + 1) * ((k : ℝ) + 1)) / ((i : ℝ) * k)) := by
  have h : 0 < η ∧ η < 1 := by
    rw [show η = _ from p₃]
    exact factor_bounds hi hk
  refine ⟨h.1, h.2, neg_pos.mpr (Real.log_neg h.1 h.2), ?_⟩
  rw [← Real.log_inv, show η = _ from p₃, factor_product, inv_div]

/-- A.5 C4. The native multiplicities 2 → 3 → 2 close. The separate
occurrence counts H = 3 and L = 1 give η = 1/3 and positive loss.
They even satisfy the finite-factor equality for i = 2 and k = 1. -/
theorem native_return_with_loss :
    (Real.log 3 - Real.log 2) + (Real.log 2 - Real.log 3) = 0 ∧
    FiniteEfficiency (1 / 3) 2 1 ∧ 0 < -Real.log (1 / 3) := by
  have h : FiniteEfficiency (1 / 3) 2 1 := by
    norm_num [FiniteEfficiency, factor]
  exact ⟨by ring, h, (efficiency_and_loss (by decide) (by decide) h).2.2.1⟩

/-! ## P4 • Representative-peer recurrence -/

/-- The first argument is the local closure asymmetry. The last two
arguments are counts over a common comparison domain, enclosing first.
Positive count hypotheses are supplied where the ratio is used. -/
def RecurrenceLaw (dA out bg scale : ℝ) (enclosing peer : ℕ) : Prop :=
  dA = (out + bg) * scale * ((enclosing : ℝ) / (peer : ℝ))

variable {dA out bg scale : ℝ} {N a b : ℕ}

/-- Ratio and weighted forms of P4 agree for a positive local denominator. -/
theorem weighted_iff (ha : 0 < a) :
    RecurrenceLaw dA out bg scale N a ↔
      dA * (a : ℝ) = (out + bg) * scale * (N : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold RecurrenceLaw
  rw [← mul_div_assoc, eq_div_iff ha'.ne']

/-- A.5 C6. Only the background-associated term survives in this case. -/
theorem zero_productive (ha : 0 < a) (p₄ : RecurrenceLaw dA 0 bg scale N a) :
    dA = bg * scale * ((N : ℝ) / (a : ℝ)) ∧
      dA * (a : ℝ) = bg * scale * (N : ℝ) := by
  constructor
  · simpa only [RecurrenceLaw, zero_add] using p₄
  · simpa only [zero_add] using (weighted_iff ha).mp p₄

/-- Positive recurrence counts, unit scale, nonzero closure asymmetry
and zero productive constraint are simultaneously possible in P4. -/
theorem zero_productive_witness :
    ∃ d s : ℝ, RecurrenceLaw d 0 1 s 1 1 ∧ 0 < s ∧ 0 < d := by
  exact ⟨1, 1, by norm_num [RecurrenceLaw]⟩

/-- A.5 C7. Both hypotheses use the same enclosing relation and domain. -/
theorem representative_invariance {dA₁ dA₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p₄a : RecurrenceLaw dA₁ out bg scale N a)
    (p₄b : RecurrenceLaw dA₂ out bg scale N b) :
    dA₁ * (a : ℝ) = dA₂ * (b : ℝ) :=
  ((weighted_iff ha).mp p₄a).trans ((weighted_iff hb).mp p₄b).symm

theorem normalized_relation (hN : 0 < N) (ha : 0 < a)
    (p₄ : RecurrenceLaw dA out bg scale N a) :
    dA / ((N : ℝ) / (a : ℝ)) = (out + bg) * scale := by
  have h : (0 : ℝ) < (N : ℝ) / (a : ℝ) := by positivity
  exact (div_eq_iff h.ne').mpr p₄

/-! ## P5 • Background and occurrence-count loss -/

/-- P5 identifies a background increment in log coordinates with loss. -/
def SecondLaw (dΦ η : ℝ) : Prop := dΦ = -Real.log η

/-- A.5 C5. The orientation assumption and P5 both appear explicitly. -/
theorem background_sign {dΦ η : ℝ} (hη : 0 < η) (h₁ : η ≤ 1)
    (p₅ : SecondLaw dΦ η) :
    0 ≤ dΦ ∧ (dΦ = 0 ↔ η = 1) ∧ (0 < dΦ ↔ η < 1) := by
  rw [show dΦ = _ from p₅]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hη.le h₁), ?_, ?_⟩
  · rw [neg_eq_zero, Real.log_eq_zero]
    constructor
    · rintro (h | h | h) <;> linarith
    · exact fun h => Or.inr (Or.inl h)
  · rw [neg_pos, Real.log_neg_iff hη]

/-- P3 and P5 together predict a strictly positive background increment
for finite positive i and k in the asymmetric regime. Neither identification
is inferred from the arithmetic of the factors. -/
theorem finite_background {dΦ η : ℝ} {i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (p₃ : FiniteEfficiency η i k) (p₅ : SecondLaw dΦ η) :
    0 < dΦ ∧ dΦ = Real.log ((((i : ℝ) + 1) * ((k : ℝ) + 1)) / ((i : ℝ) * k)) := by
  rw [show dΦ = _ from p₅]
  exact (efficiency_and_loss hi hk p₃).2.2

/-- For positive raw counts P5 is equivalent to a cross-product relation.
It does not identify the separate counts. -/
theorem background_cross_product {before after high low : ℝ}
    (hb : 0 < before) (ha : 0 < after) (hh : 0 < high) (hl : 0 < low) :
    SecondLaw (Real.log (after / before)) (low / high) ↔
      after * low = high * before := by
  unfold SecondLaw
  rw [← Real.log_inv, inv_div]
  constructor
  · intro h
    have heq := congrArg Real.exp h
    rw [Real.exp_log (div_pos ha hb), Real.exp_log (div_pos hh hl)] at heq
    exact (div_eq_div_iff hb.ne' hl.ne').mp heq
  · intro h
    exact congrArg Real.log ((div_eq_div_iff hb.ne' hl.ne').mpr h)

/-! ## A.5 C8–9 • Stable compatibility and local background -/

/-- C8's set-theoretic content. Any property forced by the allowed joint
realizations on the first repetition is forced on every repetition.
The relation need not select a unique pair or a probability measure. -/
theorem stable_compatibility {X : Type*} {D : ℕ → Set X} {Q : X → Prop}
    (stable : ∀ n, D n = D 0) (forced : ∀ x ∈ D 0, Q x) :
    ∀ n, ∀ x ∈ D n, Q x := by
  intro n
  rw [stable n]
  exact forced

/-- Two different realized pairs can obey the same fixed equality rule. -/
theorem stable_pair_witness :
    ∃ D : ℕ → Set (Bool × Bool), (∀ n, D n = D 0) ∧
      (∀ n, ∀ x ∈ D n, x.1 = x.2) ∧
      (false, false) ∈ D 0 ∧ (true, true) ∈ D 1 ∧
      (false, false) ≠ (true, true) := by
  exact ⟨fun _ => {x | x.1 = x.2}, fun _ => rfl, fun _ _ h => h, rfl, rfl, by decide⟩

/-- C9's local statement. Common background cannot distinguish two
macrostates within the same boundary. Across-boundary geometry is defined
separately by the two quantities in A.3 Theorem 15. -/
theorem local_background {I : Type*} {background : I → ℝ}
    (positive : ∀ i, 0 < background i) :
    (∀ i k, Real.log (background k) - Real.log (background i) = 0) ↔
      (∀ i k, background k = background i) := by
  constructor
  · intro h i k
    exact Real.log_injOn_pos (positive k) (positive i) (sub_eq_zero.mp (h i k))
  · intro common i k
    rw [common i k, sub_self]

end R2D.PartI.Realization
end
