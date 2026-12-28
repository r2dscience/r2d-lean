/-
R²D • What unregistered projections determine
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A record is a finite list of lines, each specified by its values L,R at
two reference stations. An intermediate station reads aL+bR after clearing
the denominator a+b. Each projection retains multiplicities but can lose
the assignment of the individual lines. The algebra does not require
positive coefficients. For a physical intermediate station use a,b > 0.
-/
namespace R2D.Stereo

abbrev Lines := List (Int × Int)
def left (u : Lines) := u.map Prod.fst
def right (u : Lines) := u.map Prod.snd
def middle (a b : Int) (u : Lines) :=
  u.map (fun p => a*p.1+b*p.2)
def disparities (u : Lines) := u.map (fun p => p.1-p.2)
def sq (z : Int) := z*z
def moment (l : List Int) := (l.map sq).sum

/-- Each endpoint projection can be reordered separately. -/
def SameEnds (u v : Lines) : Prop :=
  (left u).Perm (left v) ∧ (right u).Perm (right v)

theorem sum_perm {u v : List Int} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem moment_perm {u v : List Int} (h : u.Perm v) : moment u = moment v :=
  sum_perm (h.map sq)

theorem disparity_total (u : Lines) :
    (disparities u).sum = (left u).sum - (right u).sum := by
  induction u with
  | nil => decide
  | cons p u ih =>
    simp only [disparities,left,right,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem ends_determine_total {u v : Lines} (h : SameEnds u v) :
    (disparities u).sum = (disparities v).sum := by
  rw [disparity_total,disparity_total,sum_perm h.1,sum_perm h.2]

theorem single_line (a b L R : Int) :
    (a+b)*(a*sq L+b*sq R)-sq (a*L+b*R) = (a*b)*sq (L-R) := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc]
  simp only [Int.mul_left_comm L a, Int.mul_left_comm R a, Int.mul_left_comm L b,
    Int.mul_left_comm R b, Int.mul_left_comm b a, Int.mul_comm R L]
  omega

/-- The sum of squared disparities is recoverable without registration. -/
theorem second_moment (a b : Int) (u : Lines) :
    (a+b)*(a*moment (left u)+b*moment (right u))-moment (middle a b u)
      = (a*b)*moment (disparities u) := by
  induction u with
  | nil => simp [left,right,middle,disparities,moment]
  | cons p u ih =>
    have h := single_line a b p.1 p.2
    simp only [left,right,middle,disparities,moment,List.map_cons,List.sum_cons] at ih ⊢
    simp only [Int.mul_add] at ih h ⊢
    omega

/-- With the two endpoint lists fixed up to permutation, equality of
    intermediate squared sums is equivalent to equality of the squared
    disparity sums. This statement only needs a and b to be nonzero. -/
theorem moment_iff {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0)
    {u v : Lines} (h : SameEnds u v) :
    moment (middle a b u) = moment (middle a b v) ↔
    moment (disparities u) = moment (disparities v) := by
  have hu := second_moment a b u
  have hv := second_moment a b v
  rw [moment_perm h.1,moment_perm h.2] at hu
  constructor
  · intro e
    rw [e] at hu
    exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero ha hb) (hu.symm.trans hv)
  · intro e
    rw [e] at hu
    omega

theorem three_determine_square_sum {a b : Int} (ha : 0 < a) (hb : 0 < b)
    {u v : Lines} (h : SameEnds u v)
    (g : (middle a b u).Perm (middle a b v)) :
    moment (disparities u) = moment (disparities v) :=
  (moment_iff (by omega : a ≠ 0) (by omega : b ≠ 0) h).mp (moment_perm g)

/-- Effect of exchanging two right endpoints while keeping the left fixed. -/
theorem exchange (L M R S : Int) :
    moment (disparities [(L,S),(M,R)]) - moment (disparities [(L,R),(M,S)]) =
    2*((L-M)*(R-S)) := by
  simp only [moment,disparities,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    sq,Int.mul_sub,Int.sub_mul,Int.mul_comm R L,Int.mul_comm R M,
    Int.mul_comm S L,Int.mul_comm S M]
  omega

theorem distinct_pairings {a b L M R S : Int}
    (ha : 0 < a) (hb : 0 < b) (hl : L ≠ M) (hr : R ≠ S) :
    ¬ (middle a b [(L,S),(M,R)]).Perm (middle a b [(L,R),(M,S)]) := by
  intro g
  have h : SameEnds [(L,S),(M,R)] [(L,R),(M,S)] :=
    ⟨List.Perm.refl _,List.Perm.swap R S []⟩
  have e := three_determine_square_sum ha hb h g
  have t := exchange L M R S
  have nz := Int.mul_ne_zero (by omega : L-M ≠ 0) (by omega : R-S ≠ 0)
  omega

theorem pair_example :
    SameEnds [(4,0),(6,2)] [(4,2),(6,0)] ∧
    moment (disparities [(4,0),(6,2)]) = 32 ∧
    moment (disparities [(4,2),(6,0)]) = 40 ∧
    middle 3 1 [(4,0),(6,2)] = [12,20] ∧
    middle 3 1 [(4,2),(6,0)] = [14,18] := by
  exact ⟨⟨List.Perm.refl _,List.Perm.swap 2 0 []⟩, by decide⟩

def first : Lines := [(7,3),(8,6),(9,0)]
def second : Lines := [(7,6),(8,0),(9,3)]

theorem three_views_agree :
    SameEnds first second ∧ (middle 3 1 first).Perm (middle 3 1 second) := by
  constructor
  · exact ⟨List.Perm.refl _,
      (List.perm_append_comm (l₁ := [(3:Int)]) (l₂ := [6,0]))⟩
  · exact List.perm_append_comm (l₁ := [(24:Int),30]) (l₂ := [27])

theorem three_disparities :
    disparities first = [4,2,9] ∧ disparities second = [1,8,6] ∧
    (disparities first).sum = 15 ∧ (disparities second).sum = 15 ∧
    moment (disparities first) = 101 ∧ moment (disparities second) = 101 := by
  decide

theorem three_insufficient : ¬ (disparities first).Perm (disparities second) := by
  intro h
  have t : (9:Int) ∈ disparities second := h.mem_iff.mp (by decide)
  exact (by decide : (9:Int) ∉ disparities second) t

end R2D.Stereo
