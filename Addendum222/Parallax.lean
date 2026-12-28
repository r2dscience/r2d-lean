/-
Copyright © 2026 Josh E. Baker. All rights reserved.
A parity ambiguity for any prescribed finite set of projection parameters.
-/
import Std

namespace R2D.Parallax

structure Line where
  L : Int
  d : Int
  deriving DecidableEq, Repr

abbrev Scene := List Line

def read (t : Int) (p : Line) : Int := p.L - t * p.d

def shift (u b : Int) (p : Line) : Line := ⟨p.L+b*u,p.d+b⟩

def view (t : Int) (s : Scene) := s.map (read t)

theorem shift_read (t u b : Int) (p : Line) :
    read t (shift u b p) = read t p + b*(u-t) := by
  simp only [shift,read, Int.mul_add,Int.mul_sub,Int.mul_comm t b]
  omega

theorem shifted_view (t u b : Int) (s : Scene) :
    view t (s.map (shift u b)) = (view t s).map (fun z => z + b*(u-t)) := by
  simp only [view,List.map_map]
  apply List.map_congr_left
  intro p _
  exact shift_read t u b p

theorem shift_invisible (u b : Int) (s : Scene) :
    view u (s.map (shift u b)) = view u s := by
  simp [shifted_view]

structure Pair where
  even : Scene
  odd : Scene
  deriving DecidableEq, Repr

def extend (t b : Int) (Q : Pair) : Pair :=
  ⟨Q.even ++ Q.odd.map (shift t b), Q.odd ++ Q.even.map (shift t b)⟩

/-- The weight of a time is indexed by the number of entries to its right. -/
def build (p : Line) (b : Nat → Int) : List Int → Pair
  | [] => ⟨[p],[]⟩
  | t :: ts => extend t (b ts.length) (build p b ts)

def Agree (t : Int) (Q : Pair) : Prop :=
  (view t Q.even).Perm (view t Q.odd)

theorem view_append (t : Int) (s r : Scene) :
    view t (s ++ r) = view t s ++ view t r := List.map_append

theorem agree_here (t b : Int) (Q : Pair) : Agree t (extend t b Q) := by
  simp only [Agree,extend,view_append,shift_invisible]
  exact List.perm_append_comm

theorem agree_preserved {t : Int} {Q : Pair} (h : Agree t Q) (u b : Int) :
    Agree t (extend u b Q) := by
  simp only [Agree,extend,view_append,shifted_view]
  exact List.Perm.append h (List.Perm.map (fun z => z+b*(u-t)) (List.Perm.symm h))

/-- The unlabelled observations, including multiplicities, agree at every
specified time. The permutation is allowed to vary between the views. -/
theorem agree_all (p : Line) (b : Nat → Int) (ts : List Int) (t : Int) (h : t ∈ ts) :
    Agree t (build p b ts) := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    rw [build]
    rcases List.mem_cons.mp h with he|hg
    · subst u
      exact agree_here _ _ _
    · exact agree_preserved (ih hg) _ _

theorem size_sum (p : Line) (b : Nat → Int) (ts : List Int) :
    (build p b ts).even.length + (build p b ts).odd.length = 2 ^ ts.length := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [build,extend,List.length_append,List.length_map,List.length_cons,Nat.pow_succ]
    omega

theorem sizes (p : Line) (b : Nat → Int) (ts : List Int) (h : ts ≠ []) :
    (build p b ts).even.length = 2 ^ (ts.length-1) ∧
    (build p b ts).odd.length = 2 ^ (ts.length-1) := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    have he := size_sum p b ts
    simp only [build,extend,List.length_append,List.length_map,List.length_cons,
      Nat.add_sub_cancel]
    omega

theorem base_even (p : Line) (b : Nat → Int) (ts : List Int) :
    p ∈ (build p b ts).even := by
  induction ts with
  | nil => exact List.mem_cons_self
  | cons t ts ih => exact List.mem_append_left _ ih

theorem lower_bounds (p : Line) (b : Nat → Int) (hb : ∀ n, 0 < b n)
    (ts : List Int) :
    (∀ q ∈ (build p b ts).even, p.d ≤ q.d) ∧
    (∀ q ∈ (build p b ts).odd, p.d < q.d) := by
  induction ts with
  | nil => simp [build]
  | cons t ts ih =>
    have ht := hb ts.length
    simp only [build,extend,List.mem_append,List.mem_map]
    constructor
    · rintro q (h|⟨r,hr,rfl⟩)
      · exact ih.1 q h
      · have := ih.2 r hr
        simp only [shift]
        omega
    · rintro q (h|⟨r,hr,rfl⟩)
      · exact ih.2 q h
      · have := ih.1 r hr
        simp only [shift]
        omega

theorem positive (p : Line) (hp : 0 < p.d) (b : Nat → Int) (hb : ∀ n, 0 < b n)
    (ts : List Int) :
    ∀ q ∈ ((build p b ts).even ++ (build p b ts).odd), 0 < q.d := by
  obtain ⟨he,ho⟩ := lower_bounds p b hb ts
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact Int.lt_of_lt_of_le hp (he q h)
  · exact Int.lt_trans hp (ho q h)

theorem distinct_disparities (p : Line) (b : Nat → Int) (hb : ∀ n, 0 < b n)
    (ts : List Int) :
    ¬ ((build p b ts).even.map Line.d).Perm ((build p b ts).odd.map Line.d) := by
  intro he
  have h := he.mem_iff.mp (List.mem_map.mpr ⟨p,base_even p b ts,rfl⟩)
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
  have := (lower_bounds p b hb ts).2 q hq
  omega

theorem different_scenes (p : Line) (b : Nat → Int) (hb : ∀ n, 0 < b n)
    (ts : List Int) :
    ¬ (build p b ts).even.Perm (build p b ts).odd := by
  intro h
  exact distinct_disparities p b hb ts (h.map Line.d)

/-- Every nonempty finite schedule admits two positive-disparity scenes of equal
size with different disparities and identical observations at all those times. -/
theorem ambiguity (ts : List Int) (h : ts ≠ []) :
    ∃ s r : Scene,
      s.length = 2 ^ (ts.length - 1) ∧ r.length = 2 ^ (ts.length - 1) ∧
      (∀ p ∈ s ++ r, 0 < p.d) ∧ ¬ (s.map Line.d).Perm (r.map Line.d) ∧
      (∀ t ∈ ts, (view t s).Perm (view t r)) := by
  let p : Line := ⟨0,1⟩
  let b := fun (_ : Nat) => (1:Int)
  exact ⟨_,_,(sizes p b ts h).1,(sizes p b ts h).2,
    positive p (by decide) b (fun _ => Int.zero_lt_one) ts,
    distinct_disparities p b (fun _ => Int.zero_lt_one) ts, agree_all p b ts⟩

end R2D.Parallax
