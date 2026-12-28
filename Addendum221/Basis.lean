/-
R²D • The number of joint answers under two affine binary readings
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The type X of admitted answers and the index type I of the separating
columns are arbitrary. Each column may have its own integer coefficients
and its own nonzero denominator. The two readings need not realize a
full square in the upper bound.
-/
namespace R2D.Basis

variable {X I : Type}

def bit (b : Bool) : Int := if b then 1 else 0

def joint (P Q : X → Bool) (x : X) : Bool × Bool := (P x, Q x)

def Affine (P Q f : X → Bool) : Prop :=
  ∃ d a b c : Int, d ≠ 0 ∧
    ∀ x, d * bit (f x) = a + b * bit (P x) + c * bit (Q x)

def Separates (F : I → X → Bool) : Prop :=
  ∀ x y, (∀ i, F i x = F i y) → x = y

theorem bit_injective (u v : Bool) (h : bit u = bit v) : u = v := by
  cases u <;> cases v <;> simp_all [bit]

theorem cancel_denominator {d x y : Int} (hd : d ≠ 0) (h : d*x = d*y) : x = y := by
  have hz : d*(x-y) = 0 := by rw [Int.mul_sub,h,Int.sub_self]
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz).resolve_left hd)

/-- Every column is constant on each joint-answer fiber. -/
theorem affine_factor {P Q f : X → Bool} (hf : Affine P Q f)
    (x y : X) (h : joint P Q x = joint P Q y) : f x = f y := by
  obtain ⟨d,a,b,c,hd,ev⟩ := hf
  have hp : P x = P y := congrArg Prod.fst h
  have hq : Q x = Q y := congrArg Prod.snd h
  apply bit_injective
  apply cancel_denominator hd
  rw [ev x,ev y,hp,hq]

/-- An arbitrary separating family of affine binary columns embeds the
answer domain in the four possible reports of the two readings. -/
theorem joint_injective (P Q : X → Bool) (F : I → X → Bool)
    (hs : Separates F) (ha : ∀ i, Affine P Q (F i)) :
    ∀ x y, joint P Q x = joint P Q y → x = y := by
  intro x y h
  exact hs x y (fun i => affine_factor (ha i) x y h)

/-- Conversely, a missing distinction produces a column that cannot
be affine in the two proposed readings. -/
theorem missing_column (P Q : X → Bool) (F : I → X → Bool)
    (hs : Separates F) (x y : X) (hne : x ≠ y)
    (h : joint P Q x = joint P Q y) :
    ∃ i, ¬ Affine P Q (F i) := by
  apply Classical.byContradiction
  intro hf
  exact hne (joint_injective P Q F hs
    (fun i => Classical.byContradiction (fun hi => hf ⟨i,hi⟩)) x y h)

/-- The mixed second difference of an affine column vanishes, including
when the denominator differs from one or is negative. -/
theorem checkerboard {P Q f : X → Bool} (hf : Affine P Q f)
    (u v w z : X)
    (hu : joint P Q u = (false,false)) (hv : joint P Q v = (false,true))
    (hw : joint P Q w = (true,false)) (hz : joint P Q z = (true,true)) :
    bit (f u) + bit (f z) = bit (f v) + bit (f w) := by
  obtain ⟨d,a,b,c,hd,ev⟩ := hf
  simp only [joint,Prod.mk.injEq] at hu hv hw hz
  apply cancel_denominator hd
  rw [Int.mul_add,Int.mul_add,ev u,ev z,ev v,ev w,
      hu.1,hu.2,hv.1,hv.2,hw.1,hw.2,hz.1,hz.2]
  omega

/-- On the complete square, the checkerboard condition also constructs
an integer affine representation with denominator one. -/
theorem full_square_iff (f : Bool × Bool → Bool) :
    Affine Prod.fst Prod.snd f ↔
      bit (f (false,false)) + bit (f (true,true)) =
        bit (f (false,true)) + bit (f (true,false)) := by
  constructor
  · intro h
    exact checkerboard h _ _ _ _ rfl rfl rfl rfl
  · intro h
    refine ⟨1,bit (f (false,false)),
      bit (f (true,false)) - bit (f (false,false)),
      bit (f (false,true)) - bit (f (false,false)),by decide,?_⟩
    rintro ⟨p,q⟩
    cases p <;> cases q <;>
      simp only [bit, Bool.false_eq_true, if_false, if_true,
        Int.mul_zero, Int.mul_one, Int.one_mul] at * <;> omega

end R2D.Basis
