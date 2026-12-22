import R2DFormalGen.Compatibility
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring
open R2DFormalGen
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace R2DFormalGen.Profiles

theorem sgn_eq_one (x : ℝ) : sgn x = 1 ↔ x = 0 := by
  by_cases h : x < 0
  · simp [sgn, h, ne_of_lt h]
  · by_cases h' : x = 0
    · simp [sgn, h, h']
    · simp [sgn, h, h']

theorem sgn_mono {x y : ℝ} (h : x ≤ y) : sgn x ≤ sgn y := by
  by_cases hn : x<0
  · simp [sgn, hn]
  · by_cases hz : x=0
    · subst x
      have hy : ¬ y<0 := not_lt.mpr h
      by_cases hy0 : y=0 <;> simp [sgn, hy, hy0]
    · have hx : 0<x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      have hy : 0<y := lt_of_lt_of_le hx h
      simp [sgn, hn, hz, not_lt_of_ge hy.le, ne_of_gt hy]

theorem sgn_lt_sound {x y : ℝ} (h : x < y) :
    sgn x ≤ sgn y ∧ ¬(sgn x=1 ∧ sgn y=1) := by
  refine ⟨sgn_mono h.le, ?_⟩
  rintro ⟨hx, hy⟩
  rw [(sgn_eq_one x).mp hx, (sgn_eq_one y).mp hy] at h
  exact (lt_irrefl 0 h)

theorem sgn_ne_sound {x y : ℝ} (h : x ≠ y) :
    ¬(sgn x=1 ∧ sgn y=1) := by
  rintro ⟨hx,hy⟩
  exact h ((sgn_eq_one x).mp hx |>.trans ((sgn_eq_one y).mp hy).symm)

theorem sgn_sub_sound (x y : ℝ) :
    addAllowed (sgn x) (2 - sgn y) (sgn (x-y)) := by
  rw [← sgn_neg y, sub_eq_add_neg]
  exact sgn_add x (-y)

theorem choice_sound {x a b : ℝ} (h : x=a ∨ x=b) :
    sgn x=sgn a ∨ sgn x=sgn b := by
  rcases h with rfl | rfl <;> simp

/- Exact enclosing relational projection in a general finite or infinite domain. -/
def Join {A X B : Type} (Γ : A → X → B → Prop) (a : A) (x : X) (b : B) : Prop :=
  (∃ b', Γ a x b') ∧ (∃ a', Γ a' x b)

theorem join_contains {A X B : Type} {Γ : A → X → B → Prop}
    {a : A} {x : X} {b : B} (h : Γ a x b) : Join Γ a x b :=
  ⟨⟨b,h⟩,⟨a,h⟩⟩

theorem join_exact_iff {A X B : Type} (Γ : A → X → B → Prop) :
    (∀ a x b, Join Γ a x b → Γ a x b) ↔
    (∀ a a' x b b', Γ a x b' → Γ a' x b → Γ a x b) := by
  constructor
  · intro h a a' x b b' h1 h2
    exact h a x b ⟨⟨b',h1⟩,⟨a',h2⟩⟩
  · intro h a x b hj
    obtain ⟨⟨b',h1⟩,⟨a',h2⟩⟩ := hj
    exact h a a' x b b' h1 h2

-- Model extract: bamboo_radial_gradient:local_quadratic_profile has h = a+b.
def Radial (n a h b : Nat) : Prop :=
  1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a+b=h

theorem radial_continuation_unique {n a h b b' : Nat}
    (h1 : Radial n a h b) (h2 : Radial n a h b') : b=b' := by
  unfold Radial at h1 h2
  omega

-- Both exact projected pair relationships hold, but the enclosing relation does not.
theorem radial_nonrectangular : Join (Radial 20) 1 21 1 ∧ ¬ Radial 20 1 21 1 := by
  constructor
  · exact ⟨⟨20, by unfold Radial; decide⟩,⟨20, by unfold Radial; decide⟩⟩
  · unfold Radial; decide

def pairs20 : List (Nat × Nat) :=
  (List.range' 1 20).flatMap fun a =>
    (List.range' 1 20).map fun b => (a,b)
def admitted20 : Nat :=
  ((List.range' 2 39).map fun h =>
    (pairs20.filter fun (a,b) => decide (a+b=h)).length).sum
def joined20 : Nat :=
  ((List.range' 2 39).map fun h =>
    ((List.range' 1 20).filter fun a => decide (a+1≤h ∧ h≤a+20)).length *
    ((List.range' 1 20).filter fun b => decide (b+1≤h ∧ h≤b+20)).length).sum
theorem radial_projection_exact {n a h : Nat} (ha : 1 ≤ a ∧ a ≤ n) :
    (∃ b, Radial n a h b) ↔ a+1≤h ∧ h≤a+n := by
  constructor
  · rintro ⟨b,hb⟩
    unfold Radial at hb
    omega
  · intro hb
    refine ⟨h-a, ?_⟩
    unfold Radial
    omega

-- The pairwise-join count increases by 2*n^2+2*n+1 when
-- extending the grid from n to n+1. This is the square-fiber sum.
def squareFiberSum : Nat → Nat
  | 0 => 0
  | n+1 => squareFiberSum n + 2*n*n + 2*n + 1

theorem squareFiberSum_closed (n : Nat) :
    3*squareFiberSum n = 2*n*n*n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 3*(squareFiberSum n + 2*n*n + 2*n + 1) =
      2*(n+1)*(n+1)*(n+1)+(n+1)
    calc
      _ = 3*squareFiberSum n + (6*n*n + 6*n + 3) := by ring
      _ = _ := by rw [ih]; ring

-- Compare two different continuation relations with the same marginal counts.
-- The diagonal is a deliberately incorrect countermodel, not a second physical law.
theorem center_diagonal_disjoint (a b : Nat) :
    Radial 20 a 21 b → a=b → False := by
  intro hr he
  unfold Radial at hr
  omega

theorem center_sufficient_read_injective {Q : Type} (q : Nat → Q)
    (hs : ∀ a a', 1≤a → a≤20 → 1≤a' → a'≤20 → q a=q a' →
      ∀ b, Radial 20 a 21 b ↔ Radial 20 a' 21 b)
    {a a' : Nat} (ha : 1≤a ∧ a≤20) (ha' : 1≤a' ∧ a'≤20)
    (hq : q a=q a') : a=a' := by
  have h1 : Radial 20 a 21 (21-a) := by unfold Radial; omega
  have h2 := (hs a a' ha.1 ha.2 ha'.1 ha'.2 hq (21-a)).mp h1
  unfold Radial at h1 h2
  omega

-- The scaled PNIPAM strain model uses -57 t and -18 t, units of 10^-4.
theorem bilayer_joint_iff (i j : ℝ) :
    (∃ t : ℝ, -57*t = -57*i ∧ -18*t = -18*j) ↔ i=j := by
  constructor
  · rintro ⟨t,h1,h2⟩
    linarith
  · intro h
    subst j
    exact ⟨i,rfl,rfl⟩

set_option maxHeartbeats 0 in
theorem radial_grid_counts : admitted20 = 400 ∧ joined20 = 5340 := by decide

-- No arbitrary pairing can preserve a one-to-one conditional continuation profile.
def temperatures : List Nat := List.range 20
def strainCandidates := temperatures.flatMap fun i => temperatures.map fun j => (i,j)
def strainJoint := strainCandidates.filter fun (i,j) => decide (i=j)
theorem bilayer_grid_counts : strainCandidates.length = 400 ∧ strainJoint.length = 20 := by decide

#print axioms sgn_mono
#print axioms join_exact_iff
#print axioms squareFiberSum_closed
#print axioms center_diagonal_disjoint
#print axioms center_sufficient_read_injective
#print axioms radial_grid_counts
#print axioms bilayer_grid_counts
#print axioms bilayer_joint_iff
end R2DFormalGen.Profiles
