/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Rounds

/-!
Visit the interior splits in order. A true value of s i reverses
the factor at split i. The products are never rounded.
-/
namespace R2D228.Switches
open R2D228.Rounds

def hi (N i : Nat) := (i+1)*(N-i+1)
def lo (N i : Nat) := i*(N-i)

def product (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => product f n * f (n+1)

def A (N : Nat) (s : Nat → Bool) := product (fun i => if s i then lo N i else hi N i)
def C (N : Nat) (s : Nat → Bool) := product (fun i => if s i then hi N i else lo N i)
def U (N : Nat) (s : Nat → Bool) := product (fun i => if s i then hi N i else 1)
def V (N : Nat) (s : Nat → Bool) := product (fun i => if s i then lo N i else 1)
def straight (_ : Nat) := false
def Repeats (N : Nat) (s : Nat → Bool) :=
  ∃ b, AllRounds (A N s) (C N s) (N-1) b

theorem product_pos {f : Nat → Nat} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → 0 < f i) : 0 < product f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact Nat.mul_pos (ih (fun i p l => h i p (by omega))) (h _ (by omega) (by omega))

theorem product_dvd (f : Nat → Nat) {i n : Nat} (h : i ≤ n) :
    product f i ∣ product f n := by
  induction n with
  | zero => have k : i = 0 := by omega
            rw [k]; exact Nat.dvd_refl _
  | succ n ih =>
    by_cases k : i = n+1
    · rw [k]; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

variable {N n : Nat}

theorem hi_pos (N i : Nat) : 0 < hi N i := Nat.mul_pos (by omega) (by omega)

theorem lo_pos {i : Nat} (h : 0 < i) (k : i < N) : 0 < lo N i :=
  Nat.mul_pos h (by omega)

theorem A_pos (s : Nat → Bool) (h : n < N) : 0 < A N s n := by
  apply product_pos
  intro i hi hi'
  split
  · exact lo_pos hi (by omega)
  · exact hi_pos N i

theorem C_pos (s : Nat → Bool) (h : n < N) : 0 < C N s n := by
  apply product_pos
  intro i hi hi'
  split
  · exact hi_pos N i
  · exact lo_pos hi (by omega)

theorem U_pos (s : Nat → Bool) (N n : Nat) : 0 < U N s n := by
  apply product_pos
  intro i _ _
  split
  · exact hi_pos N i
  · decide

theorem repeats_iff (s : Nat → Bool) (hn : 0 < N) :
    Repeats N s ↔ C N s (N-1) ∣ A N s (N-1) := by
  exact all_rounds_iff rfl rfl (C_pos s (by omega)) (fun _ h => product_dvd _ h)

theorem telescoping (h : n < N) :
    A N straight n * (N-n) = C N straight n * ((n+1)*N) := by
  induction n with
  | zero => simp [A,C,product]
  | succ n ih =>
    have k := ih (by omega)
    have eq : N-(n+1)+1 = N-n := by omega
    change (A N straight n * hi N (n+1)) * (N-(n+1)) =
      (C N straight n * lo N (n+1)) * ((n+1+1)*N)
    unfold hi lo
    rw [eq]
    calc
      _ = (A N straight n * (N-n))*((n+1+1)*(N-(n+1))) := by ac_rfl
      _ = _ := by rw [k]; ac_rfl

theorem straight_square (h : 0 < N) :
    A N straight (N-1) = C N straight (N-1) * N^2 := by
  have k := telescoping (n:=N-1) (N:=N) (by omega)
  rw [show N-(N-1) = 1 by omega, Nat.mul_one,show N-1+1 = N by omega,←Nat.pow_two] at k
  exact k

theorem always_one (h : 0 < N) : Repeats N straight :=
  (repeats_iff straight h).mpr ⟨N^2,straight_square h⟩

theorem factor_flip (x y : Nat) (t : Bool) :
    (if t then y else x) * y * (if t then x else 1)^2 =
    (if t then x else y) * x * (if t then y else 1)^2 := by
  cases t <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.pow_two] <;> ac_rfl

theorem combine {a b c d u v i j k l r t : Nat} (h : a*b*u^2 = c*d*v^2)
    (g : i*j*r^2 = k*l*t^2) :
    (a*i)*(b*j)*(u*r)^2 = (c*k)*(d*l)*(v*t)^2 := by
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ = (a*b*u^2)*(i*j*r^2) := by ac_rfl
    _ = _ := by rw [h,g]; ac_rfl

theorem flipped_product (N : Nat) (s : Nat → Bool) (n : Nat) :
    A N s n * C N straight n * (U N s n)^2 =
    C N s n * A N straight n * (V N s n)^2 := by
  induction n with
  | zero => rfl
  | succ n ih => exact combine ih (factor_flip (hi N (n+1)) (lo N (n+1)) (s (n+1)))

theorem signed_square (s : Nat → Bool) (h : 0 < N) :
    A N s (N-1) * (U N s (N-1))^2 = C N s (N-1) * (N * V N s (N-1))^2 := by
  have t := flipped_product N s (N-1)
  rw [straight_square h] at t
  apply Nat.mul_right_cancel (C_pos straight (n:=N-1) (N:=N) (by omega))
  rw [Nat.mul_pow]
  exact (show _ = A N s (N-1) * C N straight (N-1) * (U N s (N-1))^2 by ac_rfl).trans
    (t.trans (by ac_rfl))

theorem integral_square {a c u v : Nat} (cp : 0 < c) (up : 0 < u)
    (h : a*u^2 = c*v^2) (d : c ∣ a) : ∃ k, a = c*k^2 := by
  obtain ⟨j,rfl⟩ := d
  rw [Nat.mul_assoc] at h
  have t := Nat.mul_left_cancel cp h
  have f : u^2 ∣ v^2 := ⟨j,by rw [←t,Nat.mul_comm]⟩
  obtain ⟨k,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp f
  rw [Nat.mul_pow,Nat.mul_comm j] at t
  have eq := Nat.mul_left_cancel (Nat.pow_pos up) t
  exact ⟨k,by rw [eq]⟩

theorem repeated_square (s : Nat → Bool) (h : 0 < N) (r : Repeats N s) :
    ∃ k, 0 < k ∧ A N s (N-1) = C N s (N-1)*k^2 := by
  obtain ⟨k,t⟩ := integral_square (C_pos s (by omega)) (U_pos s _ _)
    (signed_square s h) ((repeats_iff s h).mp r)
  have u := A_pos s (N:=N) (n:=N-1) (by omega)
  refine ⟨k,?_,t⟩
  by_cases e : k = 0
  · simp [e] at t
    omega
  · omega

end R2D228.Switches
