/-
R²D • Two directed counts and a common reading of balanced repetitions
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A permitted change uses positive ratios a/b and c/d on two counts.
Only integer instances are used. The two ratios are initially unrelated.
The key test needs just two instances of the same change, one exchange
of the roles and the distinction between the two balanced repetitions.
It neither assumes a product reading nor gives the test a temporal unit.
-/
namespace R2D.Mirror

def Positive (a b c d : Nat) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d

def Change (a b c d p q u v : Nat) : Prop :=
  u*b = p*a ∧ v*d = q*c

def Reciprocal (a b c d : Nat) : Prop := a*c = b*d

variable {α : Type}

def Symmetric (C : Nat → Nat → α) : Prop := ∀ p q, C p q = C q p

def Faithful (C : Nat → Nat → α) : Prop :=
  ∀ {m n : Nat}, 0 < m → 0 < n → C m m = C n n → m = n

def Keeps (a b c d : Nat) (C : Nat → Nat → α) : Prop :=
  ∀ {p q u v}, Change a b c d p q u v → C p q = C u v

def PairCount (p q : Nat) := p*q

variable {a b c d p q u v : Nat} {C : Nat → Nat → α}

/-- Invertibility on the admitted pairs requires no relation between the ratios. -/
theorem reverse :
    Change a b c d p q u v ↔ Change b a d c u v p q := by
  unfold Change
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem joined {l m x y : Nat} (h : Change a b c d p q u v)
    (g : Change a b c d l m x y) :
    Change a b c d (p+l) (q+m) (u+x) (v+y) := by
  unfold Change
  simp only [Nat.add_mul,h.1,h.2,g.1,g.2,and_self]

theorem composed {e f g h x y : Nat} (r : Change a b c d p q u v)
    (s : Change e f g h u v x y) :
    Change (a*e) (b*f) (c*g) (d*h) p q x y := by
  constructor
  · calc
      x*(b*f) = x*f*b := by ac_rfl
      _ = u*b*e := by rw [s.1]; ac_rfl
      _ = p*(a*e) := by rw [r.1]; ac_rfl
  · calc
      y*(d*h) = y*h*d := by ac_rfl
      _ = v*d*g := by rw [s.2]; ac_rfl
      _ = q*(c*g) := by rw [r.2]; ac_rfl

theorem first_change (a b c d : Nat) :
    Change a b c d (b*d) (b*d) (a*d) (b*c) := by
  exact ⟨by ac_rfl,by ac_rfl⟩

theorem second_change (a b c d : Nat) :
    Change a b c d (b*c) (a*d) (a*c) (a*c) := by
  exact ⟨by ac_rfl,by ac_rfl⟩

/-- No global map need be available. These are the exact comparisons used. -/
theorem finite_test
    (f : C (b*d) (b*d) = C (a*d) (b*c))
    (s : C (a*d) (b*c) = C (b*c) (a*d))
    (g : C (b*c) (a*d) = C (a*c) (a*c))
    (dist : C (b*d) (b*d) = C (a*c) (a*c) → b*d = a*c) :
    Reciprocal a b c d := by
  exact (dist (f.trans (s.trans g))).symm

theorem reciprocal_of_test (h : Positive a b c d) (k : Keeps a b c d C)
    (s : Symmetric C) (f : Faithful C) : Reciprocal a b c d := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  exact finite_test (k (first_change a b c d)) (s _ _)
    (k (second_change a b c d)) (f (Nat.mul_pos hb hd) (Nat.mul_pos ha hc))

/-- After the test, exchanging the roles makes the same change undo itself. -/
theorem mirror_inverse (h : Positive a b c d) (k : Reciprocal a b c d)
    (r : Change a b c d p q u v) : Change a b c d v u q p := by
  unfold Reciprocal at k
  constructor
  · apply Nat.eq_of_mul_eq_mul_right h.2.2.2
    calc
      q*b*d = q*(b*d) := by ac_rfl
      _ = q*c*a := by rw [←k]; ac_rfl
      _ = v*a*d := by rw [←r.2]; ac_rfl
  · apply Nat.eq_of_mul_eq_mul_right h.2.1
    calc
      p*d*b = p*(b*d) := by ac_rfl
      _ = p*a*c := by rw [←k]; ac_rfl
      _ = u*c*b := by rw [←r.1]; ac_rfl

theorem product_cleared (r : Change a b c d p q u v) :
    u*v*(b*d) = p*q*(a*c) := by
  calc
    u*v*(b*d) = u*b*(v*d) := by ac_rfl
    _ = p*q*(a*c) := by rw [r.1,r.2]; ac_rfl

theorem pair_count_kept (h : Positive a b c d) (k : Reciprocal a b c d) :
    Keeps a b c d PairCount := by
  intro p q u v r
  have e := product_cleared r
  unfold Reciprocal at k
  rw [k] at e
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h.2.1 h.2.2.2) e).symm

theorem pair_count_symmetric : Symmetric PairCount := Nat.mul_comm

theorem pair_count_faithful : Faithful PairCount := by
  intro m n _ _ h
  apply (Nat.pow_left_inj (show 2 ≠ 0 by decide)).mp
  simpa only [Nat.pow_two,PairCount] using h

theorem reciprocal_iff_pair_count (h : Positive a b c d) :
    Reciprocal a b c d ↔ Keeps a b c d PairCount :=
  ⟨pair_count_kept h,fun k => reciprocal_of_test h k pair_count_symmetric pair_count_faithful⟩

/-- A common reading can be arbitrary and need not rank off-diagonal pairs. -/
theorem reciprocal_iff_reading (h : Positive a b c d) :
    Reciprocal a b c d ↔ ∃ R : Nat → Nat → Nat,
      Keeps a b c d R ∧ Symmetric R ∧ Faithful R :=
  ⟨fun k => ⟨PairCount,pair_count_kept h k,pair_count_symmetric,pair_count_faithful⟩,
   by rintro ⟨R,z,s,f⟩; exact reciprocal_of_test h z s f⟩

/-- Conditional on allowing all positive rational reciprocal changes,
    the product distinguishes the equivalence classes exactly. -/
theorem all_changes_iff_product (hp : 0 < p) (hu : 0 < u) :
    (∃ a b c d, Positive a b c d ∧ Reciprocal a b c d ∧ Change a b c d p q u v)
      ↔ p*q = u*v := by
  constructor
  · rintro ⟨a,b,c,d,h,k,r⟩
    exact pair_count_kept h k r
  · intro e
    refine ⟨u,p,p,u,⟨hu,hp,hp,hu⟩,Nat.mul_comm u p,Nat.mul_comm u p,?_⟩
    rw [Nat.mul_comm v u,←e,Nat.mul_comm p q]

/-- Only the phase of the product modulo two is visible. -/
def phase (p q : Nat) := (p*q)%2

theorem phase_symmetric : Symmetric phase := by
  intro p q
  unfold phase
  rw [Nat.mul_comm p q]

theorem phase_kept : Keeps 3 1 1 1 phase := by
  intro p q u v r
  obtain ⟨e,h⟩ := r
  simp only [Nat.mul_one] at e h
  have g : u*v = p*q*3 := by rw [e,h]; ac_rfl
  unfold phase
  rw [g]
  omega

theorem phase_aliases : ¬ Faithful phase := by
  intro h
  have e := h (m:=1) (n:=3) (by decide) (by decide) (by decide)
  omega

theorem nonreciprocal_phase :
    Positive 3 1 1 1 ∧ ¬ Reciprocal 3 1 1 1 ∧ phase 1 1 ≠ phase 2 2 ∧
    Change 3 1 1 1 1 1 3 1 ∧ Change 1 3 1 1 3 1 1 1 := by
  simp [Positive,Reciprocal,phase,Change]

/-- Balanced repetitions survive but exchanging the two roles changes this reading. -/
def biased (p q : Nat) := p*p*q

theorem biased_faithful : Faithful biased := by
  intro m n _ _ h
  apply (Nat.pow_left_inj (show 3 ≠ 0 by decide)).mp
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,biased] using h

theorem biased_kept : Keeps 2 1 1 4 biased := by
  intro p q u v r
  obtain ⟨e,h⟩ := r
  simp only [Nat.mul_one] at e h
  unfold biased
  rw [e,←h,show 4 = 2*2 by decide]
  ac_rfl

theorem biased_asymmetric : ¬ Symmetric biased := by
  intro h
  exact (by decide : biased 2 1 ≠ biased 1 2) (h _ _)

theorem nonreciprocal_bias : Positive 2 1 1 4 ∧ ¬ Reciprocal 2 1 1 4 ∧
    Change 2 1 1 4 1 4 2 1 ∧ PairCount 1 4 ≠ PairCount 2 1 := by
  simp [Positive,Reciprocal,Change,PairCount]

end R2D.Mirror
