/-
R²D • Which comparisons must survive a cut?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A block remembers complementary endpoint increments p,q and an additive
reading d along a specified passage. An admissible nonempty block has
p,q > 0 and 0 ≤ d ≤ √(pq), with the last inequality cleared of roots.
The empty continuation is included separately. For positive integers
r,s the station reading is time r s / (2rs), with the first coordinate
scaled by s/r. The mixed score is a further test, not an inference from
station times.
-/
namespace R2D.Carry

structure Block where
  p : Int
  q : Int
  d : Int
  deriving Repr, DecidableEq

def valid (u : Block) : Prop :=
  0 < u.p ∧ 0 < u.q ∧ 0 ≤ u.d ∧ u.d*u.d ≤ u.p*u.q

def empty : Block := ⟨0,0,0⟩
def join (u v : Block) : Block := ⟨u.p+v.p,u.q+v.q,u.d+v.d⟩
def time (r s : Int) (u : Block) := s*s*u.p + r*r*u.q
def mixed (u : Block) := u.p+u.q+2*u.d
def segment (a b : Int) : Block := ⟨a*a,b*b,a*b⟩

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

theorem twice_le {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c*c ≤ a*b) : 2*c ≤ a+b := by
  by_cases h : 2*c ≤ a+b
  · exact h
  · have e := Int.mul_self_lt_mul_self (show 0 ≤ a+b by omega)
      (show a+b < 2*c by omega)
    have t : 2*c*(2*c) = 4*(c*c) := by
      rw [show (4:Int) = 2*2 by decide]
      ac_rfl
    rw [t] at e
    have s := square (a-b)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm b a] at s e
    omega

theorem valid_segment {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    valid (segment a b) := by
  exact ⟨Int.mul_pos ha ha,Int.mul_pos hb hb,Int.le_of_lt (Int.mul_pos ha hb),
    (show a*b*(a*b) ≤ a*a*(b*b) by rw [show a*b*(a*b)=a*a*(b*b) by ac_rfl]; omega)⟩

theorem cross {u v : Block} (hu : valid u) (hv : valid v) :
    2*(u.d*v.d) ≤ u.p*v.q + v.p*u.q := by
  obtain ⟨hp,hq,_,hd⟩ := hu
  obtain ⟨hp',hq',_,hd'⟩ := hv
  apply twice_le (Int.le_of_lt (Int.mul_pos hp hq')) (Int.le_of_lt (Int.mul_pos hp' hq))
  calc
    _ = u.d*u.d*(v.d*v.d) := by ac_rfl
    _ ≤ u.p*u.q*(v.p*v.q) :=
      Int.mul_le_mul hd hd' (square v.d) (Int.le_of_lt (Int.mul_pos hp hq))
    _ = _ := by ac_rfl

theorem valid_join {u v : Block} (hu : valid u) (hv : valid v) :
    valid (join u v) := by
  have h := cross hu hv
  simp only [valid,join, Int.mul_add, Int.add_mul, Int.mul_comm v.d u.d] at hu hv ⊢
  omega

theorem join_empty (u : Block) : join u empty = u ∧ join empty u = u := by
  simp [join,empty]

theorem associative (u v w : Block) :
    join (join u v) w = join u (join v w) := by simp [join,Int.add_assoc]

theorem order_lost (u v : Block) : join u v = join v u := by
  simp [join, Int.add_comm]

theorem time_add (r s : Int) (u v : Block) :
    time r s (join u v) = time r s u + time r s v := by
  simp only [time, join, Int.mul_add]
  omega

theorem mixed_add (u v : Block) : mixed (join u v) = mixed u + mixed v := by
  simp only [mixed,join,Int.mul_add]
  omega

theorem gap (r s a b : Int) :
    time r s (segment a b) - 2*r*s*(a*b) = (s*a-r*b)*(s*a-r*b) := by
  have h1 : s*s*(a*a)=s*a*(s*a) := by ac_rfl
  have h2 : r*r*(b*b)=r*b*(r*b) := by ac_rfl
  have h3 : 2*r*s*(a*b)=2*(s*a*(r*b)) := by ac_rfl
  simp only [time,segment,Int.mul_sub,Int.sub_mul,h1,h2,h3,Int.mul_comm (r*b) (s*a)]
  omega

theorem lowest_station (r s a b : Int) :
    2*r*s*(a*b) ≤ time r s (segment a b) ∧
    (time r s (segment a b) = 2*r*s*(a*b) ↔ s*a=r*b) := by
  have h := gap r s a b
  have := square (s*a-r*b)
  refine ⟨by omega,?_,?_⟩
  · intro he
    by_cases hx : s*a=r*b
    · exact hx
    · have hn : s*a-r*b ≠ 0 := by omega
      have := Int.mul_ne_zero hn hn
      omega
  · intro he
    rw [he, Int.sub_self, Int.zero_mul] at h
    omega

theorem block_bound {u : Block} (hu : valid u) (r s : Int) :
    2*r*s*u.d ≤ time r s u := by
  have h0 : 2*r*s*u.d = 2*(r*s*u.d) := by ac_rfl
  rw [h0]
  obtain ⟨hp,hq,_,hd⟩ := hu
  apply twice_le (Int.mul_nonneg (square s) (Int.le_of_lt hp))
    (Int.mul_nonneg (square r) (Int.le_of_lt hq))
  calc
    _ = r*s*(r*s)*(u.d*u.d) := by ac_rfl
    _ ≤ r*s*(r*s)*(u.p*u.q) := Int.mul_le_mul_of_nonneg_left hd (square (r*s))
    _ = _ := by ac_rfl

/-- A common station attains the lower bound for the whole exactly
when both parts separately attain it there. -/
theorem join_tight {u v : Block} (hu : valid u) (hv : valid v) (r s : Int) :
    time r s (join u v) = 2*r*s*(join u v).d ↔
    time r s u = 2*r*s*u.d ∧ time r s v = 2*r*s*v.d := by
  rw [time_add]
  simp only [join,Int.mul_add]
  have := block_bound hu r s
  have := block_bound hv r s
  omega

theorem segment_mixed (a b : Int) : mixed (segment a b) = (a+b)*(a+b) := by
  simp only [mixed,segment,Int.mul_add,Int.add_mul,Int.mul_comm b a]
  omega

/-- All admissible continuation labels, including the empty test. -/
def sameTimes (u v : Block) : Prop :=
  ∀ w, w = empty ∨ valid w → ∀ r s : Int, 0 < r → 0 < s →
    time r s (join u w) = time r s (join v w)

def sameScores (u v : Block) : Prop :=
  ∀ w, w = empty ∨ valid w → mixed (join u w) = mixed (join v w)

theorem two_stations (u v : Block) :
    time 1 1 u = time 1 1 v ∧ time 2 1 u = time 2 1 v ↔
      u.p = v.p ∧ u.q = v.q := by
  simp only [time,Int.one_mul]
  omega

theorem endpoint_iff (u v : Block) :
    sameTimes u v ↔ u.p = v.p ∧ u.q = v.q := by
  constructor
  · intro h
    have h1 := h empty (Or.inl rfl) 1 1 (by decide) (by decide)
    have h2 := h empty (Or.inl rfl) 2 1 (by decide) (by decide)
    rw [(join_empty u).1,(join_empty v).1] at h1 h2
    exact (two_stations u v).mp ⟨h1,h2⟩
  · rintro ⟨hp,hq⟩ w _ r s _ _
    simp only [time,join,hp,hq]

theorem three_tests (u v : Block) :
    time 1 1 u = time 1 1 v ∧ time 2 1 u = time 2 1 v ∧ mixed u = mixed v ↔ u = v := by
  cases u
  cases v
  simp only [time,mixed,Int.one_mul,Block.mk.injEq]
  omega

theorem continuation_iff (u v : Block) :
    sameTimes u v ∧ sameScores u v ↔ u = v := by
  constructor
  · rintro ⟨h,g⟩
    have e := (two_stations u v).mpr ((endpoint_iff u v).mp h)
    have t := g empty (Or.inl rfl)
    rw [(join_empty u).1,(join_empty v).1] at t
    exact (three_tests u v).mp ⟨e.1,e.2,t⟩
  · rintro rfl
    exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

def unbroken : Block := ⟨5,5,5⟩
def broken : Block := join (segment 1 2) (segment 2 1)

theorem invisible_duration :
    valid unbroken ∧ valid broken ∧ sameTimes unbroken broken ∧
    mixed unbroken = 20 ∧ mixed broken = 18 ∧ unbroken.d ≠ broken.d := by
  refine ⟨by unfold valid; decide,by unfold valid; decide,(endpoint_iff _ _).mpr ?_,by decide,by decide,by decide⟩
  decide

/-- Even retaining the duration need not preserve the intermediate mark. -/
theorem invisible_order :
    join (segment 1 2) (segment 2 1) = join (segment 2 1) (segment 1 2) ∧
    time 2 1 (segment 1 2) = 17 ∧ time 2 1 (segment 2 1) = 8 :=
  ⟨order_lost _ _,by decide,by decide⟩

end R2D.Carry
