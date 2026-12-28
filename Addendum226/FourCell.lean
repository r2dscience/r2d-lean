/-
R²D • The common count and the three contrasts of a joint record
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
Four labels 00, 01, 10 and 11 carry counts u, v, w and z. The algebra
allows integer differences. For nonnegative counts, like and unlike
pairs are ordered and drawn with replacement. A common calibration of
the three contrasts is separate from the choice of a physical clock.
-/
namespace R2D.FourCell

def N (u v w z : Int) := u+v+w+z
def x (u v w z : Int) := u+v-w-z
def y (u v w z : Int) := u-v+w-z
def z' (u v w z : Int) := u-v-w+z

def A (u v w z : Int) := u^2+v^2+w^2+z^2
def U (u v w z : Int) := (N u v w z)^2-A u v w z
def Q (u v w z : Int) :=
  (N u v w z)^2-(x u v w z)^2-(y u v w z)^2-(z' u v w z)^2

variable (u v w z r s t h : Int)

theorem recover :
    N u v w z + x u v w z + y u v w z + z' u v w z = 4*u ∧
    N u v w z + x u v w z - y u v w z - z' u v w z = 4*v ∧
    N u v w z - x u v w z + y u v w z - z' u v w z = 4*w ∧
    N u v w z - x u v w z - y u v w z + z' u v w z = 4*z := by
  unfold N x y z'
  omega

theorem axial_factors :
    N u v w z + x u v w z = 2*(u+v) ∧ N u v w z - x u v w z = 2*(w+z) ∧
    N u v w z + y u v w z = 2*(u+w) ∧ N u v w z - y u v w z = 2*(v+z) ∧
    N u v w z + z' u v w z = 2*(u+z) ∧ N u v w z - z' u v w z = 2*(v+w) := by
  unfold N x y z'
  omega

theorem additive_coordinates :
    N (u+r) (v+s) (w+t) (z+h) = N u v w z + N r s t h ∧
    x (u+r) (v+s) (w+t) (z+h) = x u v w z + x r s t h ∧
    y (u+r) (v+s) (w+t) (z+h) = y u v w z + y r s t h ∧
    z' (u+r) (v+s) (w+t) (z+h) = z' u v w z + z' r s t h := by
  unfold N x y z'
  omega

theorem fixed_total (eq : N u v w z = N r s t h) :
    (x u v w z = x r s t h ∧ y u v w z = y r s t h ∧ z' u v w z = z' r s t h)
    ↔ (u=r ∧ v=s ∧ w=t ∧ z=h) := by
  unfold N at eq
  unfold x y z'
  omega

theorem equal_contrasts :
    (x u v w z = x r s t h ∧ y u v w z = y r s t h ∧ z' u v w z = z' r s t h)
    ↔ (u-r = v-s ∧ u-r = w-t ∧ u-r = z-h) := by
  unfold x y z'
  omega

theorem common_change :
    (x u v w z = 0 ∧ y u v w z = 0 ∧ z' u v w z = 0) ↔
    (u=v ∧ u=w ∧ u=z) := by
  unfold x y z'
  omega

/-- The differences preserving a total are exactly the integer trades
    between the first three labels and the fourth. -/
theorem fixed_total_changes :
    N u v w z = N r s t h ↔
      ∃ a b c : Int, u=r+a ∧ v=s+b ∧ w=t+c ∧ z=h-a-b-c := by
  unfold N
  constructor
  · intro e
    exact ⟨u-r,v-s,w-t,by omega⟩
  · rintro ⟨a,b,c,e⟩
    omega

abbrev Reading := Int → Int → Int → Int → Int

def linear (a b c d : Int) : Reading := fun i j k l => a*i+b*j+c*k+d*l

def Additive (f : Reading) :=
  ∀ i j k l m n p q : Int, f (i+m) (j+n) (k+p) (l+q) = f i j k l + f m n p q

/-- The three adjacent swaps generate all label permutations. -/
def Invariant (f : Reading) :=
  ∀ i j k l : Int, f i j k l = f j i k l ∧ f i j k l = f i k j l ∧
    f i j k l = f i j l k

theorem linear_additive (a b c d : Int) : Additive (linear a b c d) := by
  intro i j k l m n p q
  simp only [linear,Int.mul_add]
  omega

theorem all_equal (a : Int) : linear a a a a u v w z = a*N u v w z := by
  simp only [linear,N,Int.mul_add]

theorem invariant_iff (a b c d : Int) :
    Invariant (linear a b c d) ↔ a=b ∧ b=c ∧ c=d := by
  constructor
  · intro e
    have p := (e 1 0 0 0).1
    have q := (e 0 1 0 0).2.1
    have r' := (e 0 0 1 0).2.2
    simp only [linear,Int.mul_zero,Int.mul_one] at p q r'
    omega
  · rintro ⟨rfl,rfl,rfl⟩ i j k l
    simp only [linear]
    omega

theorem additive_int (f : Int → Int) (g : ∀ a b, f (a+b) = f a+f b) (n : Int) :
    f n = f 1*n := by
  have zero : f 0=0 := by
    have h0 := g 0 0
    rw [Int.add_zero] at h0
    omega
  have pos (m : Nat) : f (m : Int) = f 1*(m : Int) := by
    induction m with
    | zero => simpa only [Int.natCast_zero,Int.mul_zero] using zero
    | succ m ih =>
      rw [Int.natCast_succ,g,ih,Int.mul_add,Int.mul_one]
  cases n with
  | ofNat m => exact pos m
  | negSucc m =>
    have hp := pos (m+1)
    have hn : Int.negSucc m = -((m+1 : Nat) : Int) := by omega
    have plus := g ((m+1 : Nat) : Int) (Int.negSucc m)
    rw [hn,Int.add_right_neg,zero,hp] at plus
    rw [hn,Int.mul_neg]
    omega

theorem additive_linear (f : Reading) (g : Additive f) :
    f = linear (f 1 0 0 0) (f 0 1 0 0) (f 0 0 1 0) (f 0 0 0 1) := by
  funext i j k l
  have e₁ := additive_int (fun m => f m 0 0 0)
    (fun a b => by simpa using g a 0 0 0 b 0 0 0) i
  have e₂ := additive_int (fun m => f 0 m 0 0)
    (fun a b => by simpa using g 0 a 0 0 0 b 0 0) j
  have e₃ := additive_int (fun m => f 0 0 m 0)
    (fun a b => by simpa using g 0 0 a 0 0 0 b 0) k
  have e₄ := additive_int (fun m => f 0 0 0 m)
    (fun a b => by simpa using g 0 0 0 a 0 0 0 b) l
  have e₅ := g i 0 0 0 0 j 0 0
  have e₆ := g i j 0 0 0 0 k 0
  have e₇ := g i j k 0 0 0 0 l
  simp only [Int.add_zero,Int.zero_add] at e₅ e₆ e₇
  unfold linear
  omega

theorem invariant_additive_iff (f : Reading) :
    (Additive f ∧ Invariant f) ↔ ∃ a : Int, ∀ i j k l, f i j k l = a * N i j k l := by
  constructor
  · rintro ⟨g,e⟩
    have hlin := additive_linear f g
    rw [hlin] at e
    obtain ⟨ab,bc,cd⟩ := (invariant_iff _ _ _ _).mp e
    refine ⟨f 0 0 0 1, fun i j k l => ?_⟩
    exact (congrFun (congrFun (congrFun (congrFun hlin i) j) k) l).trans
      (by rw [ab,bc,cd,all_equal])
  · rintro ⟨a,e⟩
    have hlin : f = linear a a a a := by
      funext i j k l
      rw [e,all_equal]
    rw [hlin]
    exact ⟨linear_additive _ _ _ _,(invariant_iff _ _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem square (a : Int) : a^2 = a*a := by
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem square_sum :
    (N u v w z)^2 + (x u v w z)^2 + (y u v w z)^2 + (z' u v w z)^2 =
      4 * A u v w z := by
  simp only [N,x,y,z',A,square,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub]
  omega

theorem unlike_pairs :
    U u v w z = 2*(u*v+u*w+u*z+v*w+v*z+w*z) := by
  simp only [U,A,N,square,Int.add_mul,Int.mul_add,
    Int.mul_comm v u,Int.mul_comm w u,Int.mul_comm w v,Int.mul_comm z u,
    Int.mul_comm z v,Int.mul_comm z w]
  omega

theorem signed_pairs : Q u v w z = 2 * (U u v w z - A u v w z) := by
  have e := square_sum u v w z
  unfold Q U
  omega

theorem pair_sign : 0 < Q u v w z ↔ A u v w z < U u v w z := by
  rw [signed_pairs]
  omega

theorem pair_zero : Q u v w z = 0 ↔ A u v w z = U u v w z := by
  rw [signed_pairs]
  omega

theorem axis_products :
    (N u v w z)^2-(x u v w z)^2 = 4*((u+v)*(w+z)) ∧
    (N u v w z)^2-(y u v w z)^2 = 4*((u+w)*(v+z)) ∧
    (N u v w z)^2-(z' u v w z)^2 = 4*((u+z)*(v+w)) := by
  have factor (a b c d : Int) (p : a+b = 2*c) (q : a-b = 2*d) :
      a^2-b^2 = 4*(c*d) := by
    calc
      _ = (a+b)*(a-b) := by
        simp only [square,Int.add_mul,Int.mul_sub, Int.mul_comm b a]
        omega
      _ = (2*c)*(2*d) := by rw [p,q]
      _ = 4*(c*d) := by
        rw [show (4:Int)=2*2 by decide]
        ac_rfl
  obtain ⟨a,b,c,d,e,f⟩ := axial_factors u v w z
  exact ⟨factor _ _ _ _ a b, factor _ _ _ _ c d, factor _ _ _ _ e f⟩

theorem seven_one :
    N 7 1 1 1=10 ∧ x 7 1 1 1=6 ∧ y 7 1 1 1=6 ∧ z' 7 1 1 1=6 ∧
    A 7 1 1 1=52 ∧ U 7 1 1 1=48 ∧ Q 7 1 1 1 = -8 ∧
    (N 7 1 1 1)^2-(x 7 1 1 1)^2=64 ∧ (N 7 1 1 1)^2-(y 7 1 1 1)^2=64 ∧
    (N 7 1 1 1)^2-(z' 7 1 1 1)^2=64 := by decide

end R2D.FourCell
