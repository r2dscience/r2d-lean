/-
R²D • Agreements between differences of four-place records
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The four labels are 00, 01, 10 and 11. Differences of records can
carry negative entries even when each endpoint has nonnegative counts.
The normalized agreement fraction β = N² / (4 A) is used only where
the denominator is positive. All its comparisons are cross-multiplied.
-/
namespace R2D.Recount

structure Record where
  u : Int
  v : Int
  w : Int
  z : Int
  deriving DecidableEq, Repr

def Nonnegative (a : Record) : Prop :=
  0 ≤ a.u ∧ 0 ≤ a.v ∧ 0 ≤ a.w ∧ 0 ≤ a.z

def diff (b a : Record) : Record :=
  ⟨b.u-a.u, b.v-a.v, b.w-a.w, b.z-a.z⟩

def dot (a b : Record) : Int := a.u*b.u+a.v*b.v+a.w*b.w+a.z*b.z

def N (a : Record) : Int := a.u+a.v+a.w+a.z
def A (a : Record) : Int := dot a a
def Q (a : Record) : Int := 2*((N a)^2-2*A a)

def row (a : Record) : Int := a.u+a.v
def column (a : Record) : Int := a.u+a.w

def same (a b e f : Record) : Int := dot b f+dot a e
def crossed (a b e f : Record) : Int := dot b e+dot a f

variable (a b e f : Record)

/-- Compare the two assignments of the endpoints of two changes. -/
theorem four_terms :
    dot (diff b a) (diff f e) = dot b f+dot a e-dot b e-dot a f := by
  simp only [diff,dot,Int.sub_mul,Int.mul_sub]
  omega

theorem recount :
    dot (diff b a) (diff f e) = same a b e f - crossed a b e f := by
  rw [four_terms]
  unfold same crossed
  omega

theorem comparison :
    (0 < dot (diff b a) (diff f e) ↔ crossed a b e f < same a b e f) ∧
    (dot (diff b a) (diff f e) = 0 ↔ crossed a b e f = same a b e f) ∧
    (dot (diff b a) (diff f e) < 0 ↔ same a b e f < crossed a b e f) := by
  rw [recount]
  omega

theorem dot_nonnegative (ha : Nonnegative a) (hb : Nonnegative b) :
    0 ≤ dot a b := by
  obtain ⟨u,v,w,z⟩ := ha
  obtain ⟨i,j,k,l⟩ := hb
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg u i)
    (Int.mul_nonneg v j)) (Int.mul_nonneg w k)) (Int.mul_nonneg z l)

theorem both_nonnegative (ha : Nonnegative a) (hb : Nonnegative b)
    (he : Nonnegative e) (hf : Nonnegative f) :
    0 ≤ same a b e f ∧ 0 ≤ crossed a b e f := by
  exact ⟨Int.add_nonneg (dot_nonnegative b f hb hf) (dot_nonnegative a e ha he),
    Int.add_nonneg (dot_nonnegative b e hb he) (dot_nonnegative a f ha hf)⟩

def positivePart (c : Record) : Record :=
  ⟨max c.u 0, max c.v 0, max c.w 0, max c.z 0⟩

def negativePart (c : Record) : Record :=
  ⟨max (-c.u) 0, max (-c.v) 0, max (-c.w) 0, max (-c.z) 0⟩

/-- Existence in the unrestricted count domain. The admissibility of
    a particular pair of records at a boundary is a separate condition. -/
theorem parts (c : Record) :
    Nonnegative (negativePart c) ∧ Nonnegative (positivePart c) ∧
    diff (positivePart c) (negativePart c) = c := by
  cases c
  simp only [Nonnegative,negativePart,positivePart,diff,Record.mk.injEq]
  omega

theorem representation (c : Record) :
    ∃ s t, Nonnegative s ∧ Nonnegative t ∧ diff t s = c :=
  ⟨negativePart c,positivePart c,parts c⟩

theorem represent_pair (d c : Record) :
    ∃ s t s' t', Nonnegative s ∧ Nonnegative t ∧ Nonnegative s' ∧ Nonnegative t' ∧
      diff t s = d ∧ diff t' s' = c ∧
      0 ≤ same s t s' t' ∧ 0 ≤ crossed s t s' t' ∧
      dot d c = same s t s' t' - crossed s t s' t' := by
  obtain ⟨s,t,hs,ht,hd⟩ := representation d
  obtain ⟨s',t',hs',ht',hc⟩ := representation c
  have h := both_nonnegative s t s' t' hs ht hs' ht'
  exact ⟨s,t,s',t',hs,ht,hs',ht',hd,hc,h.1,h.2,by rw [← hd,← hc,recount]⟩

theorem square (i : Int) : i^2=i*i := by
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem square_nonnegative (i : Int) : 0 ≤ i^2 := by
  rw [square]
  by_cases h : 0 ≤ i
  · exact Int.mul_nonneg h h
  · have j : 0 ≤ -i := by omega
    rw [← Int.neg_mul_neg i i]
    exact Int.mul_nonneg j j

theorem agreement_squares : A a = a.u^2+a.v^2+a.w^2+a.z^2 := by
  simp only [A,dot,square]

/-- Each product of two different labels occurs twice in N². -/
theorem off_diagonal :
    (N a)^2 - A a = 2*(a.u*a.v+a.u*a.w+a.u*a.z+a.v*a.w+a.v*a.z+a.w*a.z) := by
  simp only [N,A,dot,square,Int.add_mul,Int.mul_add,
    Int.mul_comm a.v a.u,Int.mul_comm a.w a.u,Int.mul_comm a.z a.u,
    Int.mul_comm a.w a.v,Int.mul_comm a.z a.v,Int.mul_comm a.z a.w]
  omega

theorem lower (ha : Nonnegative a) : A a ≤ (N a)^2 := by
  obtain ⟨u,v,w,z⟩ := ha
  have h := off_diagonal a
  have h1 := Int.mul_nonneg u v
  have h2 := Int.mul_nonneg u w
  have h3 := Int.mul_nonneg u z
  have h4 := Int.mul_nonneg v w
  have h5 := Int.mul_nonneg v z
  have h6 := Int.mul_nonneg w z
  omega

theorem pair_differences :
    4*A a-(N a)^2 =
    (a.u-a.v)^2+(a.u-a.w)^2+(a.u-a.z)^2+(a.v-a.w)^2+(a.v-a.z)^2+(a.w-a.z)^2 := by
  simp only [N,A,dot,square,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,
    Int.mul_comm a.v a.u,Int.mul_comm a.w a.u,Int.mul_comm a.z a.u,
    Int.mul_comm a.w a.v,Int.mul_comm a.z a.v,Int.mul_comm a.z a.w]
  omega

theorem upper : (N a)^2 ≤ 4*A a := by
  have h := pair_differences a
  have h1 := square_nonnegative (a.u-a.v)
  have h2 := square_nonnegative (a.u-a.w)
  have h3 := square_nonnegative (a.u-a.z)
  have h4 := square_nonnegative (a.v-a.w)
  have h5 := square_nonnegative (a.v-a.z)
  have h6 := square_nonnegative (a.w-a.z)
  omega

def numerator (a : Record) := (N a)^2
def denominator (a : Record) := 4*A a

theorem positive_denominator (h : 0 < N a) : 0 < denominator a := by
  have hl := Int.mul_pos h h
  have hu := upper a
  rw [square] at hu
  unfold denominator
  omega

/-- 1/4 ≤ β ≤ 1. -/
theorem beta_bounds (ha : Nonnegative a) (h : 0 < N a) :
    0 < denominator a ∧ denominator a ≤ 4*numerator a ∧ numerator a ≤ denominator a := by
  refine ⟨positive_denominator a h, ?_, upper a⟩
  have hl := lower a ha
  unfold denominator numerator
  omega

theorem normalized_difference : Q a = 2*numerator a - denominator a := by
  unfold Q numerator denominator
  omega

/-- The three comparisons of β with 1/2 in the positive denominator domain. -/
theorem half_threshold (h : 0 < N a) :
    0 < denominator a ∧
    (Q a < 0 ↔ 2*numerator a < denominator a) ∧
    (Q a = 0 ↔ 2*numerator a = denominator a) ∧
    (0 < Q a ↔ denominator a < 2*numerator a) := by
  refine ⟨positive_denominator a h, ?_⟩
  rw [normalized_difference]
  omega

def first : Record := ⟨6,2,2,0⟩
def second : Record := ⟨7,1,1,1⟩
def c : Record := ⟨-5,11,11,11⟩
def start : Record := ⟨5,0,0,0⟩
def finish : Record := ⟨0,11,11,11⟩
def balanced : Record := ⟨7,7,7,7⟩
def origin : Record := ⟨0,0,0,0⟩

theorem separate_counts :
    N first=10 ∧ N second=10 ∧ row first=8 ∧ row second=8 ∧
    column first=8 ∧ column second=8 ∧ first ≠ second := by decide

theorem balanced_test : dot first balanced=70 ∧ dot second balanced=70 := by decide

theorem signed_test : dot first c=14 ∧ dot second c = -2 := by decide

theorem c_endpoints :
    Nonnegative start ∧ Nonnegative finish ∧ diff finish start = c ∧
    N c = 28 ∧ Q c = 16 := by
  unfold Nonnegative
  decide

theorem direct_recount :
    same origin first start finish=44 ∧ crossed origin first start finish=30 ∧
    same origin second start finish=33 ∧ crossed origin second start finish=35 := by decide

theorem thresholds_example :
    A first=44 ∧ A second=52 ∧ numerator first=100 ∧ denominator first=176 ∧
    numerator second=100 ∧ denominator second=208 ∧ Q first=24 ∧ Q second = -8 := by decide

end R2D.Recount
