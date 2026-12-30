import Cyclotomic247
import R2D247.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# R²D Addendum 247 · The complete statements

Selection multiplicities, an ordinary harmonic and the real four-cycle.
A finite collection of comparisons characterizes the complex Dirichlet case.
The bounded-modulus obstruction quantifies uniformly over all candidate levels.
-/

namespace R2D247.Bridge

open R2D245.Selections R2D246.Panels R2D247.Multiplicity
open R2D247.TwoReadings.Four

/-- The Pascal counts reused from Addendum 245 agree with Mathlib at every index. -/
theorem choose_agrees (n k : ℕ) : choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [choose_zero, Nat.choose_zero_right]
    | succ k => rw [choose, Nat.choose_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero, Nat.choose_zero_right]
    | succ k => rw [choose, Nat.choose_succ_succ, ih, ih]

theorem fourth_root_imaginary (n : ℕ) : (Complex.I ^ n).im = (chi n : ℝ) := by
  have e : Complex.I ^ n = Complex.I ^ (n % 4) := by
    calc
      _ = Complex.I ^ (n % 4 + 4 * (n/4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [e]
  unfold chi readSign power
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with a | a | a | a <;>
    norm_num [a, show Complex.I^3 = -Complex.I by
      rw [show 3 = 2 + 1 by rfl, pow_succ, Complex.I_sq, neg_one_mul], Complex.I_sq]

theorem four_cycle_sine (n : ℕ) : Real.sin ((n : ℝ) * (Real.pi / 2)) = (chi n : ℝ) := by
  rw [← Complex.exp_ofReal_mul_I_im, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_div, Complex.ofReal_ofNat, mul_assoc, Complex.exp_nat_mul,
      Complex.exp_pi_div_two_mul_I, fourth_root_imaginary]

/-- One formula, including all even positions and the unoccupied count zero. -/
theorem multiplicity_harmonic (n : ℕ) :
    Real.sin ((n : ℝ) * (Real.pi / 2)) =
      (↑(choose n 1 % 2) : ℝ) * (-1 : ℝ) ^ choose n 2 := by
  rw [four_cycle_sine, single_pair_full]
  push_cast
  rfl

/-- The identity as stated in standard binomial notation. -/
theorem binomial_sine (n : ℕ) :
    (↑(Nat.choose n 1 % 2) : ℝ) * (-1 : ℝ) ^ Nat.choose n 2 =
      Real.sin ((n : ℝ) * (Real.pi / 2)) := by
  rw [← choose_agrees, ← choose_agrees, multiplicity_harmonic]

/-- No persistence assumption is needed in this formulation. -/
theorem panel_iff_dirichlet (F : ℕ → ℂ) (h1 : F 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → F (m*n) = F m * F n) :
    (∃ ts, Reads F ts) ↔ ∃ M : ℕ, 0 < M ∧ ∃ χ : DirichletCharacter ℂ M,
      ∀ n : ℕ, 0 < n → χ (n : ZMod M) = F n := by
  have s : Scalar F :=
    ⟨h1, one_ne_zero, fun {m n} => hm m n, mul_zero, fun h he => mul_left_cancel₀ h he⟩
  constructor
  · intro h
    obtain ⟨M, C, he⟩ := (reads_iff_character s).mp h
    exact ⟨M, C.pos, C.toDirichlet, fun n hn =>
      (C.toDirichlet_natCast n).trans (he n hn)⟩
  · rintro ⟨_, hM, χ, he⟩
    exact reads_iff_period.mpr ⟨_, period_of_dirichlet hM χ he⟩

/-- Exactly the same finite comparison span can be used for the continuation
classes, the Dirichlet character and the cyclotomic representation. -/
theorem common_enclosure (F : ℕ → ℂ) (h1 : F 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → F (m*n) = F m * F n)
    (hp : ∃ ts, Reads F ts) :
    ∃ (M : ℕ+) (ts : List Test) (χ : DirichletCharacter ℂ M) (ρ : Aut M →* ℂˣ),
      LeastPeriod F M ∧ span ts = M ∧
      (∀ n m, 0 < n → 0 < m → (PanelAgree ts n m ↔ profile F n = profile F m)) ∧
      (∀ n : ℕ, 0 < n → χ (n : ZMod M) = F n) ∧
      (∀ a : ℕ, 0 < a → ∀ ha : a.Coprime M, (ρ (powerAut M a ha) : ℂ) = F a) := by
  have s : Scalar F :=
    ⟨h1, one_ne_zero, fun {m n} => hm m n, mul_zero, fun h he => mul_left_cancel₀ h he⟩
  obtain ⟨_, p⟩ := reads_iff_period.mp hp
  obtain ⟨m, h⟩ := exists_least_period p
  obtain ⟨ts, he, _, ha⟩ := exact_panel h
  obtain ⟨C, hc⟩ := s.to_table h
  let M : ℕ+ := ⟨m,h.1.1⟩
  have ht : ∀ n : ℕ, 0 < n → C.toDirichlet (n : ZMod M) = F n :=
    fun n hn => (C.toDirichlet_natCast n).trans (hc n hn)
  exact ⟨M, ts, C.toDirichlet, pullback M C.toDirichlet, h, he, ha, ht,
    fun a hpos hg => (pullback_powerAut M C.toDirichlet a hg).trans (ht a hpos)⟩

/-- A single prime beats *every* character of *every* level up to K.
It can be chosen away from any prescribed finite set of primes. -/
theorem one_prime_defeats_bound (K : ℕ) {B : ℕ} (hb : 0 < B) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Coprime p B ∧
      ∀ M : ℕ, 0 < M → M ≤ K → ∀ χ : DirichletCharacter ℂ M,
        χ (p : ZMod M) = 1 := by
  obtain ⟨p, k, hp, he, hg, _⟩ :=
    PrimeFlip.masked_witness PrimeFlip.primesOneMod_mathlib hb (Nat.factorial_pos K)
  refine ⟨p, PrimeFlip.prime_iff_mathlib.mp hp, hg, ?_⟩
  intro M hM le χ
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hM le
  rw [he, hq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_mul, add_zero, map_one]

end R2D247.Bridge
