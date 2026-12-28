/-
R²D • Selection of a nontrivial unbounded comparison
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
# The three signed imbalances of a four-place comparison

K x y z says that the difference (x,y,z) is invisible to a further reading.
We assume additive closure, reversal, the exchange fixing the first imbalance
and reversing both others, and cyclic relabeling. The latter two generate the
other double sign changes. The proof requires no continuous rotations.

The theorem applies to a subgroup of integer triples, including a restricted
lattice of admissible differences. A reading on all triples factors through
finitely many residues if its invisible subgroup is nonzero. The residue
collision theorem also applies when only a subset of triples is admitted.
-/
namespace R2D.Selection

abbrev Family := Int → Int → Int → Prop

structure Symmetric (K : Family) : Prop where
  zero : K 0 0 0
  add : ∀ {x y z u v w}, K x y z → K u v w → K (x+u) (y+v) (z+w)
  neg : ∀ {x y z}, K x y z → K (-x) (-y) (-z)
  flip : ∀ {x y z}, K x y z → K x (-y) (-z)
  cycle : ∀ {x y z}, K x y z → K y z x

def Nonzero (K : Family) : Prop :=
  ∃ x y z, K x y z ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)

def Grid (K : Family) (m : Nat) : Prop :=
  ∀ i j k : Int, K (m*i) (m*j) (m*k)

variable {K : Family}

/-- Adding the double reversal cancels exactly two coordinates. -/
theorem isolate (s : Symmetric K) {x y z : Int} (h : K x y z) :
    K (2*x) 0 0 := by
  have g := s.add h (s.flip h)
  rw [show x+x=2*x by omega,show y + -y = 0 by omega,show z + -z = 0 by omega] at g
  exact g

/-- A single nonzero mark supplies a common positive step. -/
theorem axis (s : Symmetric K) (hn : Nonzero K) :
    ∃ m : Nat, 0 < m ∧ K m 0 0 := by
  have aux : ∀ a : Int, a ≠ 0 → K (2*a) 0 0 → ∃ m : Nat, 0 < m ∧ K m 0 0 := by
    intro a ha h
    refine ⟨(2*a).natAbs, Int.natAbs_pos.mpr (by omega), ?_⟩
    rcases Int.natAbs_eq (2*a) with e|e
    · rw [← e]
      exact h
    · have g := s.neg h
      rw [e] at g
      simpa using g
  obtain ⟨x,y,z,h,hx|hy|hz⟩ := hn
  · exact aux x hx (isolate s h)
  · exact aux y hy (isolate s (s.cycle h))
  · exact aux z hz (isolate s (s.cycle (s.cycle h)))

theorem multiples (s : Symmetric K) {a : Int} (h : K a 0 0) (i : Int) :
    K (a*i) 0 0 := by
  have go : ∀ n : Nat, K (a*n) 0 0 := by
    intro n
    induction n with
    | zero => simpa using s.zero
    | succ n ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
      simpa using s.add ih h
  cases i with
  | ofNat n => exact go n
  | negSucc n =>
    rw [Int.negSucc_eq, Int.mul_neg]
    simpa only [Int.natCast_succ, Int.neg_zero] using s.neg (go (n+1))

/-- K contains the entire grid, not only the three axes. -/
theorem grid_of_axis (s : Symmetric K) {m : Nat} (h : K m 0 0) :
    Grid K m := by
  intro i j k
  have hx := multiples s h i
  have hy := s.cycle (s.cycle (multiples s h j))
  have hz := s.cycle (multiples s h k)
  simpa using s.add (s.add hx hy) hz

theorem full_grid (s : Symmetric K) (hn : Nonzero K) :
    ∃ m : Nat, 0 < m ∧ Grid K m := by
  obtain ⟨m,hm,h⟩ := axis s hn
  exact ⟨m,hm,grid_of_axis s h⟩

theorem dichotomy (s : Symmetric K) :
    (∀ x y z, K x y z ↔ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (∃ m : Nat, 0 < m ∧ Grid K m) := by
  by_cases hn : Nonzero K
  · exact Or.inr (full_grid s hn)
  · left
    intro x y z
    constructor
    · intro h
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · by_cases hz : z = 0
          · exact ⟨hx,hy,hz⟩
          · exact False.elim (hn ⟨x,y,z,h,Or.inr (Or.inr hz)⟩)
        · exact False.elim (hn ⟨x,y,z,h,Or.inr (Or.inl hy)⟩)
      · exact False.elim (hn ⟨x,y,z,h,Or.inl hx⟩)
    · rintro ⟨rfl,rfl,rfl⟩
      exact s.zero

abbrev Triple := Int × Int × Int
abbrev Box (m : Nat) := Fin m × Fin m × Fin m

def Same (K : Family) (x y : Triple) : Prop :=
  K (x.1-y.1) (x.2.1-y.2.1) (x.2.2-y.2.2)

def remFin {m : Nat} (hm : 0 < m) (x : Int) : Fin m :=
  ⟨(x % m).toNat, (Int.toNat_lt (Int.emod_nonneg x (by omega))).mpr
    (Int.emod_lt_of_pos x (by omega))⟩

def encode {m : Nat} (hm : 0 < m) (x : Triple) : Box m :=
  (remFin hm x.1, remFin hm x.2.1, remFin hm x.2.2)

def liftBox {m : Nat} (t : Box m) : Triple :=
  (t.1.val,t.2.1.val,t.2.2.val)

theorem residue {m : Nat} (hm : 0 < m) (x : Int) :
    x - ((remFin hm x).val : Int) = (m:Int) * (x / m) := by
  simp only [remFin,Int.toNat_of_nonneg (Int.emod_nonneg x (show (m:Int) ≠ 0 by omega))]
  have := Int.ediv_add_emod x m
  omega

/-- Every triple is equivalent modulo K to a representative in the finite box. -/
theorem representative {m : Nat} (hm : 0 < m) (hg : Grid K m) (x : Triple) :
    Same K x (liftBox (encode hm x)) := by
  unfold Same
  simp only [encode, liftBox, residue hm]
  exact hg _ _ _

/-- No admissibility of the chosen box representatives is needed to
compare two admissible marks with equal residue codes. -/
theorem collision (s : Symmetric K) {m : Nat} (hm : 0 < m) (hg : Grid K m)
    {x y : Triple} (he : encode hm x = encode hm y) : Same K x y := by
  have a := representative hm hg x
  have b := representative hm hg y
  rw [he] at a
  unfold Same at a b ⊢
  have step (p q r : Int) : p - r + -(q-r) = p-q := by omega
  simpa only [step] using s.add a (s.neg b)

/-- A reading identifying all K-differences has at most m³ values. -/
theorem finite_image (s : Symmetric K) (hn : Nonzero K)
    {Y : Type} (read : Triple → Y) (hr : ∀ x y, Same K x y → read x = read y) :
    ∃ m : Nat, 0 < m ∧ ∃ f : Box m → Y, ∀ x, ∃ t, read x = f t := by
  obtain ⟨m,hm,hg⟩ := full_grid s hn
  exact ⟨m,hm,fun t => read (liftBox t),fun x =>
    ⟨encode hm x,hr _ _ (representative hm hg x)⟩⟩

/-- On any specified subset of the lattice, either all marks are separated
or a bounded box of codes suffices for the reading. The equivalence
hypothesis says that the invisible differences account for *all* equal
readings on this subset. No choice of basis in the image is required. -/
theorem separated_or_bounded (s : Symmetric K) (D : Triple → Prop)
    {Y : Type} (read : Triple → Y)
    (hr : ∀ x, D x → ∀ y, D y → (read x = read y ↔ Same K x y)) :
    (∀ x, D x → ∀ y, D y → read x = read y → x = y) ∨
    (∃ m : Nat, ∃ hm : 0 < m, ∀ x, D x → ∀ y, D y →
      encode hm x = encode hm y → read x = read y) := by
  rcases dichotomy s with h|⟨m,hm,hg⟩
  · left
    intro x hx y hy he
    have hp := (hr x hx y hy).mp he
    unfold Same at hp
    obtain ⟨ha,hb,hc⟩ := (h _ _ _).mp hp
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · right
    exact ⟨m,hm,fun x hx y hy he => (hr x hx y hy).mpr (collision s hm hg he)⟩

end R2D.Selection
