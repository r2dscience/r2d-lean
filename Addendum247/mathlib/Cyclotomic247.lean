import R2D247.Consequences
import Characters247
import Primes247
import Jacobi247
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Data.Complex.Basic

/-!
R²D Addendum 247 • Mathlib supplement • Josh E. Baker

The positive example uses an actual cyclotomic field over the rationals.
The action of each coprime exponent on the chosen primitive root is proved here.
The identification of this automorphism at a prime with arithmetic Frobenius
belongs to classical ramification theory and is not used as an axiom here.
-/

namespace R2D247.Bridge

open IsCyclotomicExtension Polynomial

/-- Every finite list of primes is matched by a single complex Dirichlet character. -/
theorem all_finite_dirichlet {ps : List Nat} (pr : ∀ p ∈ ps, Nat.Prime p) :
    ∃ d : Nat, 0 < d ∧ d % 8 = 5 ∧ ∃ χ : DirichletCharacter ℂ d,
      ∀ p ∈ ps, χ (p : ZMod d) = -1 := by
  obtain ⟨d, hd, h8, ⟨C, hC⟩, hs⟩ :=
    all_finite_jacobi (ps := ps) (fun p hp => PrimeFlip.prime_iff_mathlib.mpr (pr p hp))
  refine ⟨d, hd, h8, C.toDirichlet.ringHomComp (Int.castRingHom ℂ), ?_⟩
  intro p hp
  rw [MulChar.ringHomComp_apply, C.toDirichlet_natCast, hC p (pr p hp).pos, hs p hp,
    map_neg, map_one]

/-- For any level and any finite exclusion mask there is a good prime
where every character of that level returns the identity. -/
theorem one_at_good_prime {B M : Nat} (hB : 0 < B) (hM : 0 < M) :
    ∃ p : Nat, Nat.Prime p ∧ Nat.Coprime p B ∧
      ∀ χ : DirichletCharacter ℂ M, χ (p : ZMod M) = 1 := by
  obtain ⟨p, k, hp, he, hg, _⟩ :=
    PrimeFlip.masked_witness PrimeFlip.primesOneMod_mathlib hB hM
  refine ⟨p, PrimeFlip.prime_iff_mathlib.mp hp, hg, ?_⟩
  intro χ
  rw [he, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, map_one]

/-- No single complex Dirichlet character fits the prime flips globally,
even when all primes dividing B may be omitted. -/
theorem no_global_dirichlet {B : Nat} (hB : 0 < B) :
    ¬ ∃ M : Nat, 0 < M ∧ ∃ χ : DirichletCharacter ℂ M,
      ∀ p : Nat, Nat.Prime p → Nat.Coprime p B → χ (p : ZMod M) = -1 := by
  rintro ⟨_, hm, χ, hχ⟩
  obtain ⟨p, hp, hg, he⟩ := one_at_good_prime hB hm
  have absurd := (he χ).symm.trans (hχ p hp hg)
  norm_num at absurd

theorem masked_profiles_infinite {B : Nat} (hB : 0 < B) :
    ¬ FiniteProfiles (PrimeFlip.masked B) :=
  PrimeFlip.masked_infinite PrimeFlip.primesOneMod_mathlib hB

/-- The finite Galois group of the chosen rational cyclotomic field. -/
abbrev Aut (M : ℕ+) :=
  CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ

noncomputable def powers (M : ℕ+) : Aut M ≃* (ZMod (M : Nat))ˣ :=
  autEquivPow (n := M) (CyclotomicField M ℚ) (cyclotomic.irreducible_rat M.pos)

noncomputable def powerAut (M : ℕ+) (a : Nat) (ha : a.Coprime M) : Aut M :=
  (powers M).symm (ZMod.unitOfCoprime a ha)

/-- A complex character on the actual group of field automorphisms. -/
noncomputable def pullback (M : ℕ+) (χ : DirichletCharacter ℂ M) : Aut M →* ℂˣ :=
  χ.toUnitHom.comp (powers M).toMonoidHom

/-- The automorphism assigned to a coprime exponent raises the primitive
root to precisely that power. -/
theorem powerAut_zeta (M : ℕ+) (a : Nat) (ha : a.Coprime M) :
    powerAut M a ha (zeta M ℚ (CyclotomicField M ℚ)) =
      zeta M ℚ (CyclotomicField M ℚ) ^ a := by
  have hz := zeta_spec M ℚ (CyclotomicField M ℚ)
  have he : zeta M ℚ (CyclotomicField M ℚ) ^
      ((powers M (powerAut M a ha) : ZMod M).val) =
      powerAut M a ha (zeta M ℚ (CyclotomicField M ℚ)) :=
    hz.autToPow_spec ℚ (powerAut M a ha)
  rw [← he, powerAut, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime,
    ZMod.val_natCast]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf (zeta M ℚ (CyclotomicField M ℚ)) a

theorem pullback_powerAut (M : ℕ+) (χ : DirichletCharacter ℂ M)
    (a : Nat) (ha : a.Coprime M) :
    (pullback M χ (powerAut M a ha) : ℂ) = χ (a : ZMod M) := by
  change (χ.toUnitHom (powers M ((powers M).symm (ZMod.unitOfCoprime a ha))) : ℂ) = _
  rw [MulEquiv.apply_symm_apply, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime]

/-- From finite additive continuations to a single level, a Dirichlet
character and a Galois character matching on every coprime exponent. -/
theorem finite_to_cyclotomic (F : Nat → ℂ) (h1 : F 1 = 1)
    (hm : ∀ m n : Nat, 0 < m → 0 < n → F (m*n) = F m * F n)
    (hc : ∃ b : Nat, 1 < b ∧ F b ≠ 0) (hf : FiniteProfiles F) :
    ∃ M : ℕ+, ∃ χ : DirichletCharacter ℂ M, ∃ ρ : Aut M →* ℂˣ,
      (∀ n : Nat, 0 < n → χ (n : ZMod M) = F n) ∧
      (∀ a : Nat, 0 < a → ∀ ha : a.Coprime M,
        (ρ (powerAut M a ha) : ℂ) = F a) := by
  obtain ⟨m, hpos, χ, he⟩ := (finite_profiles_iff_dirichlet_of_mul F h1 hm hc).mp hf
  let M : ℕ+ := ⟨m, hpos⟩
  exact ⟨M, χ, pullback M χ, he, fun a ha hg =>
    (pullback_powerAut M χ a hg).trans (he a ha)⟩

end R2D247.Bridge
