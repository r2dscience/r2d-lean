import R2D247.Reciprocity
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
R²D Addendum 247 • Mathlib supplement • Josh E. Baker

The character constructed in the core is converted into a Mathlib
Dirichlet character with exactly the same values on positive integers.
The modulus is positive. Mathlib also permits level zero, which would
not provide a finite cycle.
-/

namespace R2D247

variable {R : Type} [CommMonoidWithZero R] {M : Nat}

/-- A residue table determines a Mathlib character at its own level. -/
noncomputable def CharacterTable.toDirichlet (C : CharacterTable R M) :
    DirichletCharacter R M := by
  letI : NeZero M := ⟨Nat.ne_of_gt C.pos⟩
  refine {
    toFun := fun x => C.value ⟨x.val, x.val_lt⟩
    map_one' := ?_
    map_mul' := ?_
    map_nonunit' := ?_ }
  · exact (congrArg C.value (Fin.ext (ZMod.val_one_eq_one_mod M))).trans C.one
  · intro x y
    exact (congrArg C.value (Fin.ext (ZMod.val_mul x y))).trans
      (C.product ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩)
  · intro x hx
    by_contra h
    have cop := (C.units ⟨x.val, x.val_lt⟩).mp h
    have hu := (ZMod.isUnit_iff_coprime x.val M).mpr cop
    rw [ZMod.natCast_zmod_val] at hu
    exact hx hu

theorem CharacterTable.toDirichlet_natCast (C : CharacterTable R M) (n : Nat) :
    C.toDirichlet (n : ZMod M) = C.atNat n := by
  letI : NeZero M := ⟨Nat.ne_of_gt C.pos⟩
  exact congrArg C.value (Fin.ext (ZMod.val_natCast M n))

/-- A Mathlib Dirichlet character of positive level repeats after one level. -/
theorem period_of_dirichlet {F : Nat → R} (hM : 0 < M) (χ : DirichletCharacter R M)
    (matchF : ∀ n : Nat, 0 < n → χ (n : ZMod M) = F n) : Period F M := by
  refine ⟨hM, ?_⟩
  intro n hn
  rw [← matchF (n + M) (by omega), ← matchF n hn, Nat.cast_add, ZMod.natCast_self,
      add_zero]

/-- The main criterion using Mathlib's own Dirichlet character type. -/
theorem finite_profiles_iff_dirichlet {F : Nat → R} (s : Scalar F) (c : Continues F) :
    FiniteProfiles F ↔ ∃ M : Nat, 0 < M ∧ ∃ χ : DirichletCharacter R M,
      ∀ n : Nat, 0 < n → χ (n : ZMod M) = F n := by
  constructor
  · intro h
    obtain ⟨M, C, he⟩ := (finite_profiles_iff_character s c).mp h
    exact ⟨M, C.pos, C.toDirichlet, fun n hn =>
      (C.toDirichlet_natCast n).trans (he n hn)⟩
  · rintro ⟨_, hM, χ, he⟩
    exact (period_of_dirichlet hM χ he).finite

/-- The same equivalence with ordinary Mathlib algebraic assumptions. -/
theorem finite_profiles_iff_dirichlet_of_mul [IsLeftCancelMulZero R] [Nontrivial R]
    (F : Nat → R) (h1 : F 1 = 1)
    (hm : ∀ m n : Nat, 0 < m → 0 < n → F (m*n) = F m * F n)
    (hc : ∃ b : Nat, 1 < b ∧ F b ≠ 0) :
    FiniteProfiles F ↔ ∃ M : Nat, 0 < M ∧ ∃ χ : DirichletCharacter R M,
      ∀ n : Nat, 0 < n → χ (n : ZMod M) = F n :=
  finite_profiles_iff_dirichlet
    ⟨h1, one_ne_zero, fun {m n} => hm m n, mul_zero, fun h he => mul_left_cancel₀ h he⟩ hc

end R2D247
