/-
R²D • Boundary marks, combination and the integer Hopf comparison
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Directional

/-!
All calculations use signed integers. 'Boundary' includes the zero mark.
For the universal two-mark decomposition, scale is a positive integer
clearing denominators. This does not assert every physical scale admits it.
-/
namespace R2D.Shell
open R2D.Directional

structure Mark where
  time : Int
  vec : Triple
  deriving DecidableEq, Repr

def Q (m : Mark) := area m.time m.vec
def Forward (m : Mark) : Prop := 0 ≤ m.time ∧ 0 ≤ Q m
def Boundary (m : Mark) : Prop := 0 ≤ m.time ∧ Q m = 0

def join (u v : Mark) : Mark :=
  ⟨u.time+v.time,⟨u.vec.x+v.vec.x, u.vec.y+v.vec.y, u.vec.z+v.vec.z⟩⟩
def diff (u v : Mark) : Mark :=
  ⟨u.time-v.time,⟨u.vec.x-v.vec.x, u.vec.y-v.vec.y, u.vec.z-v.vec.z⟩⟩
def scale (k : Int) (m : Mark) : Mark :=
  ⟨k*m.time,⟨k*m.vec.x, k*m.vec.y, k*m.vec.z⟩⟩
def mixed (u v : Mark) := u.time*v.time - dot u.vec v.vec

def hopf (a b c d : Int) : Mark :=
  ⟨sq a+sq b+sq c+sq d, ⟨2*(a*c+b*d),2*(a*d-b*c),sq a+sq b-sq c-sq d⟩⟩

theorem square_order {x y : Int} (hy : 0 ≤ y) (h : sq x ≤ sq y) : x ≤ y := by
  apply Classical.byContradiction
  intro he
  have g : y < x := by omega
  have p := Int.mul_pos (show 0 < x-y by omega) (show 0 < x+y by omega)
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm y x] at p
  unfold sq at h
  omega

theorem mixed_nonnegative {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    0 ≤ mixed u v := by
  have eu := hu.2
  have ev := hv.2
  unfold Q area at eu ev
  have du : dot u.vec u.vec = sq u.time := by omega
  have dv : dot v.vec v.vec = sq v.time := by omega
  have h := lagrange u.vec v.vec
  have g : 0 ≤ dot u.vec u.vec * dot v.vec v.vec - sq (dot u.vec v.vec) := by
    rw [h]
    exact Int.add_nonneg (Int.add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _)
  rw [du,dv,show sq u.time * sq v.time = sq (u.time*v.time) by unfold sq; ac_rfl] at g
  have z := square_order (x:=dot u.vec v.vec) (Int.mul_nonneg hu.1 hv.1) (by omega)
  unfold mixed
  omega

theorem q_join (u v : Mark) : Q (join u v) = Q u + Q v + 2*mixed u v := by
  simp only [Q,join,area,sq,mixed,dot,Int.add_mul,Int.mul_add,Int.mul_sub]
  simp only [Int.mul_comm]
  omega

theorem q_diff (u v : Mark) : Q (diff u v) = Q u + Q v - 2*mixed u v := by
  simp only [Q,diff,area,sq,mixed,dot,Int.sub_mul,Int.mul_sub,Int.mul_add]
  simp only [Int.mul_comm]
  omega

theorem q_scale (m : Mark) (k : Int) : Q (scale k m) = sq k * Q m := by
  simp only [Q,scale,area,sq,dot,Int.mul_sub,Int.mul_add]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem boundary_sum {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    Q (join u v) = 2*mixed u v := by
  rw [q_join,hu.2,hv.2]
  omega

theorem boundary_difference {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    Q (diff u v) = -Q (join u v) := by
  rw [q_diff,hu.2,hv.2,boundary_sum hu hv]
  omega

theorem boundary_forward {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    Forward (join u v) ∧ Q (diff u v) ≤ 0 := by
  have g := mixed_nonnegative hu hv
  have j := boundary_sum hu hv
  have d := boundary_difference hu hv
  exact ⟨⟨Int.add_nonneg hu.1 hv.1, by omega⟩,by omega⟩

set_option maxHeartbeats 800000 in
theorem hopf_boundary (a b c d : Int) : Boundary (hopf a b c d) := by
  constructor
  · exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (square_nonneg a)
      (square_nonneg b)) (square_nonneg c)) (square_nonneg d)
  · simp only [Q,area,hopf,sq,dot,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega

set_option maxHeartbeats 1200000 in
theorem hopf_determinant (a b c d e f g h : Int) :
    Q (join (hopf a b c d) (hopf e f g h)) =
    4 * (sq (a*g-b*h-c*e+d*f) + sq (a*h+b*g-c*f-d*e)) := by
  rw [boundary_sum (hopf_boundary a b c d) (hopf_boundary e f g h)]
  simp only [mixed,hopf,dot,sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega


theorem hopf_difference (a b c d e f g h : Int) :
    Q (diff (hopf a b c d) (hopf e f g h)) =
    -(4 * (sq (a*g-b*h-c*e+d*f) + sq (a*h+b*g-c*f-d*e))) := by
  rw [boundary_difference (hopf_boundary a b c d) (hopf_boundary e f g h),
    hopf_determinant]

theorem zero_determinant (a b c d e f g h : Int) :
    Q (join (hopf a b c d) (hopf e f g h)) = 0 ↔
      a*g-b*h-c*e+d*f = 0 ∧ a*h+b*g-c*f-d*e = 0 := by
  rw [hopf_determinant, ← square_zero (a*g-b*h-c*e+d*f),
    ← square_zero (a*h+b*g-c*f-d*e)]
  have r := square_nonneg (a*g-b*h-c*e+d*f)
  have s := square_nonneg (a*h+b*g-c*f-d*e)
  omega

theorem opposed_factorization (m : Mark) {r : Int} (hr : sq r = dot m.vec m.vec) :
    Q m = (m.time+r)*(m.time-r) := by
  rw [Q,area,← hr]
  simp only [sq,Int.add_mul,Int.mul_sub,Int.mul_comm m.time r]
  omega

/-- In one axis a factor of two clears the two half-sum denominators. -/
theorem axial_split (T r : Int) (h : -T ≤ r) (g : r ≤ T) :
    let u : Mark := ⟨T+r, ⟨T+r,0,0⟩⟩
    let v : Mark := ⟨T-r, ⟨r-T,0,0⟩⟩
    Boundary u ∧ Boundary v ∧ join u v = scale 2 ⟨T,⟨r,0,0⟩⟩ := by
  simp only [Boundary,Q,area,dot,sq,join,scale,Mark.mk.injEq,Triple.mk.injEq,
    Int.mul_zero,Int.add_zero,Int.sub_mul,Int.mul_sub]
  simp only [and_true]
  omega

def north (k : Int) : Mark := ⟨k,⟨0,0,k⟩⟩

theorem north_boundary {k : Int} (h : 0 ≤ k) : Boundary (north k) := by
  exact ⟨h,by simp [Q,area,north,sq,dot]⟩

theorem north_hopf (a b : Int) : north (sq a+sq b) = hopf a b 0 0 := by
  simp [north,hopf,sq]

def gapZ (m : Mark) : Int := m.time - m.vec.z
def residual (m : Mark) : Mark := hopf m.vec.x (-m.vec.y) (gapZ m) 0

/-- A decomposition up to one common scale, with no square-root hypothesis.
    At positive area the scale is strictly positive in the forward cone. -/
theorem split_identity (m : Mark) :
    scale (2*gapZ m) m = join (north (Q m)) (residual m) := by
  simp only [scale,join,north,Q,area,sq,dot,residual,hopf,gapZ,Mark.mk.injEq,
    Triple.mk.injEq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_zero,
    Int.zero_mul,Int.neg_mul_neg,Int.neg_mul,Int.mul_neg,Int.add_zero,Int.sub_zero]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem gapZ_positive {m : Mark} (ht : 0 ≤ m.time) (hq : 0 < Q m) :
    0 < gapZ m := by
  have h : sq m.vec.z < sq m.time := by
    have x := square_nonneg m.vec.x
    have y := square_nonneg m.vec.y
    unfold Q area dot sq at *
    omega
  have j := square_order ht (Int.le_of_lt h)
  have n : m.vec.z ≠ m.time := by
    intro e
    rw [e] at h
    omega
  unfold gapZ
  omega

theorem split {m : Mark} (hf : Forward m) :
    ∃ (k : Int) (u v : Mark), 0 < k ∧ Boundary u ∧ Boundary v ∧
      scale k m = join u v := by
  rcases hf with ⟨ht,hq⟩
  by_cases h : Q m = 0
  · exact ⟨1,m,north 0,by decide,⟨ht,h⟩,north_boundary (by decide),
      by simp [scale,join,north]⟩
  · have g := gapZ_positive ht (by omega)
    exact ⟨2*gapZ m,north (Q m),residual m,by omega,north_boundary hq,
      hopf_boundary _ _ _ _,split_identity m⟩

theorem hopf_split {m : Mark} (ht : 0 ≤ m.time) (hq : 0 < Q m) {a b : Int}
    (hab : Q m = sq a + sq b) :
    0 < 2*gapZ m ∧
    scale (2*gapZ m) m = join (hopf a b 0 0) (hopf m.vec.x (-m.vec.y) (gapZ m) 0) := by
  have h := gapZ_positive ht hq
  refine ⟨by omega, ?_⟩
  rw [split_identity,hab,north_hopf]
  rfl

def exampleMark : Mark := ⟨10,⟨6,6,2⟩⟩

theorem example_two_boundary :
    let u : Mark := ⟨9,⟨6,6,3⟩⟩
    let v : Mark := ⟨1,⟨0,0,-1⟩⟩
    Boundary u ∧ Boundary v ∧ cross u.vec v.vec ≠ origin ∧
      join u v = exampleMark ∧ Q exampleMark = 24 ∧ Q (diff u v) = -24 := by
  simp only [Boundary]
  decide

theorem example_three_hopf :
    join (join (hopf 2 0 1 1) (hopf 1 (-1) 1 0)) (hopf 0 0 1 0) = exampleMark := by
  decide


theorem square_mod_three (x : Int) :
    (x % 3 = 0 ∧ sq x % 3 = 0) ∨ sq x % 3 = 1 := by
  unfold sq
  rw [Int.mul_emod x x 3]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with g|g|g <;> rw [g] <;> decide

theorem divide_square {x : Int} (h : x % 3 = 0) : sq x = 9 * sq (x/3) := by
  have g : x = 3*(x/3) := by omega
  calc
    sq x = sq (3*(x/3)) := congrArg sq g
    _ = (3*3)*sq (x/3) := by unfold sq; ac_rfl
    _ = 9*sq (x/3) := by rfl

/-- A putative positive scale would give a smaller positive scale. -/
theorem descent {x y k : Int} (hk : 0 < k) (h : sq x + sq y = 6 * sq k) :
    0 < k/3 ∧ k/3 < k ∧ sq (x/3) + sq (y/3) = 6 * sq (k/3) := by
  have sx := square_mod_three x
  have sy := square_mod_three y
  have sk := square_mod_three k
  have hx : x%3 = 0 := by omega
  have hy : y%3 = 0 := by omega
  rw [divide_square hx,divide_square hy] at h
  have hz : k%3 = 0 := by omega
  rw [divide_square hz] at h
  omega

theorem six_obstruction {k : Int} (hk : 0 < k) (x y : Int) :
    sq x + sq y ≠ 6 * sq k := by
  generalize he : k.natAbs = n
  induction n using Nat.strongRecOn generalizing k x y with
  | ind n ih =>
    intro h
    have f := descent hk h
    have lt := Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.le_of_lt f.1) f.2.1
    rw [he] at lt
    exact ih _ lt f.1 (x/3) (y/3) rfl f.2.2

/-- Two boundary marks suffice here and three integral Hopf records
    suffice, but no positive common integer scale permits just two
    integral Hopf records. -/
theorem example_no_hopf_pair {k : Int} (hk : 0 < k) (a b c d e f g h : Int) :
    scale k exampleMark ≠ join (hopf a b c d) (hopf e f g h) := by
  intro he
  have q := congrArg Q he
  rw [q_scale,hopf_determinant,show Q exampleMark = 24 by decide] at q
  exact six_obstruction hk (a*g-b*h-c*e+d*f) (a*h+b*g-c*f-d*e) (by omega)

end R2D.Shell
