/-
R²D • Reading the sum and the difference of two boundary marks
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Shell

/-!
All witnesses are integral and every rescaling in the two equivalences
is strictly positive. A common multiple clears denominators. The marks
in the equivalences range over the forward boundary, not the potentially
smaller family represented by single integer Hopf records.
-/
namespace R2D.Difference
open R2D.Directional R2D.Shell

theorem forward_iff (m : Mark) :
    Forward m ↔ ∃ (k : Int) (u v : Mark), 0 < k ∧ Boundary u ∧ Boundary v ∧
      scale k m = join u v := by
  constructor
  · exact Shell.split
  · rintro ⟨k,u,v,hk,hu,hv,e⟩
    have h := (boundary_forward hu hv).1
    rw [← e] at h
    obtain ⟨ht,hq⟩ := h
    change 0 ≤ k*m.time at ht
    rw [q_scale] at hq
    exact ⟨Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact ht) hk,
      Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact hq)
        (show 0 < sq k from Int.mul_pos hk hk)⟩

def ray (e : Triple) : Mark := ⟨1,e⟩
def gap (m : Mark) (e : Triple) := mixed m (ray e)
def remainder (m : Mark) (e : Triple) :=
  diff (scale (2*gap m e) m) (scale (Q m) (ray e))

theorem ray_boundary {e : Triple} (h : dot e e = 1) : Boundary (ray e) := by
  exact ⟨show (0 : Int) ≤ 1 by decide, by simp [Q,area,sq,ray,h]⟩

theorem scale_boundary {n : Mark} (h : Boundary n) {k : Int} (g : 0 ≤ k) :
    Boundary (scale k n) :=
  ⟨Int.mul_nonneg g h.1,by rw [q_scale,h.2,Int.mul_zero]⟩

theorem scale_mixed (k l : Int) (u v : Mark) :
    mixed (scale k u) (scale l v) = k*l*mixed u v := by
  simp only [mixed,scale,dot,Int.mul_sub,Int.mul_add]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- An axis that exposes a nonzero difference always exists away from
    the origin. Four tests suffice. -/
theorem axis_exists {m : Mark} (h : Q m < 0) :
    ∃ e : Triple, dot e e = 1 ∧ gap m e ≠ 0 := by
  by_cases a : gap m first ≠ 0
  · exact ⟨first,by decide,a⟩
  by_cases b : gap m second ≠ 0
  · exact ⟨second,by decide,b⟩
  by_cases c : gap m third ≠ 0
  · exact ⟨third,by decide,c⟩
  refine ⟨⟨0,0,-1⟩,by decide,?_⟩
  intro d
  simp [gap,mixed,ray,first,second,third,dot] at a b c d
  have t : m.time = 0 := by omega
  have x : m.vec.x = 0 := by omega
  have y : m.vec.y = 0 := by omega
  have z : m.vec.z = 0 := by omega
  simp [Q,area,sq,dot,t,x,y,z] at h

theorem remainder_time (m : Mark) {e : Triple} (he : dot e e = 1) :
    let V := (diff m (scale m.time (ray e))).vec
    (remainder m e).time = dot V V := by
  have g := congrArg (fun t => sq m.time * t) he
  simp only [remainder,scale,ray,diff,Q,area,gap,mixed,dot,sq,
    Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_one] at g ⊢
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at g ⊢
  simp only [← Int.mul_assoc] at g ⊢
  omega

theorem remainder_boundary (m : Mark) {e : Triple} (he : dot e e = 1) :
    Boundary (remainder m e) := by
  constructor
  · rw [remainder_time m he]
    exact norm_nonneg _
  · rw [remainder,q_diff,q_scale,q_scale,(ray_boundary he).2,Int.mul_zero,
      Int.add_zero,scale_mixed]
    have g : sq (2*gap m e) * Q m =
        2*(2*gap m e * Q m * mixed m (ray e)) := by
      unfold sq gap
      ac_rfl
    rw [g,Int.sub_self]

theorem reverse_difference {m u v : Mark} {k : Int} (h : scale k m = diff u v) :
    scale (-k) m = diff v u := by
  simp only [scale,diff,Mark.mk.injEq,Triple.mk.injEq,Int.neg_mul] at h ⊢
  omega

/-- This is the axis-independent form of Shell.split_identity applied
    to negative area. Interchange the two marks if the chosen gap is negative. -/
theorem split_difference {m : Mark} (h : Q m < 0) :
    ∃ (k : Int) (u v : Mark), 0 < k ∧ Boundary u ∧ Boundary v ∧
      scale k m = diff u v := by
  obtain ⟨e,he,hg⟩ := axis_exists h
  have a := remainder_boundary m he
  have b := scale_boundary (ray_boundary he) (show 0 ≤ -Q m by omega)
  have g : scale (2*gap m e) m = diff (remainder m e) (scale (-Q m) (ray e)) := by
    simp only [remainder,diff,scale,Mark.mk.injEq,Triple.mk.injEq,Int.neg_mul]
    omega
  by_cases p : 0 < gap m e
  · exact ⟨2*gap m e,_,_,by omega,a,b,g⟩
  · exact ⟨-(2*gap m e),_,_,by omega,b,a,reverse_difference g⟩

theorem mixed_sign {k : Int} {m u v : Mark} (hk : 0 < k)
    (hu : Boundary u) (hv : Boundary v) (e : scale k m = diff u v) :
    Q m < 0 ↔ 0 < mixed u v := by
  have g := congrArg Q e
  rw [q_scale,boundary_difference hu hv,boundary_sum hu hv] at g
  constructor
  · intro h
    have f := Int.mul_neg_of_pos_of_neg (show 0 < sq k from Int.mul_pos hk hk) h
    omega
  · intro h
    apply Classical.byContradiction
    intro hn
    have f := Int.mul_nonneg (square_nonneg k) (show 0 ≤ Q m by omega)
    omega

theorem spacelike_iff (m : Mark) :
    Q m < 0 ↔ ∃ (k : Int) (u v : Mark), 0 < k ∧ Boundary u ∧ Boundary v ∧
      0 < mixed u v ∧ scale k m = diff u v := by
  constructor
  · intro h
    obtain ⟨k,u,v,hk,hu,hv,e⟩ := split_difference h
    exact ⟨k,u,v,hk,hu,hv,(mixed_sign hk hu hv e).mp h,e⟩
  · rintro ⟨k,u,v,hk,hu,hv,p,e⟩
    exact (mixed_sign hk hu hv e).mpr p

theorem paired_example :
    let h := hopf 2 0 1 1
    let k := hopf 2 0 1 (-1)
    join h k = ⟨12,⟨8,0,4⟩⟩ ∧ Q (join h k) = 64 ∧
    diff h k = ⟨0,⟨0,8,0⟩⟩ ∧ Q (diff h k) = -64 := by decide


theorem zero_time {m : Mark} (h : Boundary m) (ht : m.time = 0) :
    m.vec = origin := by
  have g := h.2
  simp only [Q,area,ht,sq,Int.mul_zero] at g
  exact (norm_zero _).mp (by omega)

theorem equal_time_zero {a b : Mark} (ht : a.time = b.time)
    (h : Q (diff a b) = 0) : a = b := by
  have t : (diff a b).time = 0 := by simp [diff,ht]
  have g := zero_time (m:=diff a b) ⟨by omega,h⟩ t
  rcases a with ⟨_,⟨_,_,_⟩⟩
  rcases b with ⟨_,⟨_,_,_⟩⟩
  simp only [diff,origin,Mark.mk.injEq,Triple.mk.injEq] at g ht ⊢
  omega

/-- For two nonzero marks the equality compares their directions
    after clearing both time denominators. It includes the degenerate
    case where at least one mark is zero. -/
theorem mixed_zero_iff {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    mixed u v = 0 ↔ scale v.time u = scale u.time v := by
  have a := scale_boundary hu hv.1
  have b := scale_boundary hv hu.1
  have g := boundary_difference a b
  rw [boundary_sum a b,scale_mixed] at g
  constructor
  · intro h
    apply equal_time_zero
    · exact Int.mul_comm _ _
    · simpa only [h,Int.mul_zero,Int.neg_zero] using g
  · intro h
    by_cases et : u.time = 0
    · simp [mixed,et,zero_time hu et,origin,dot]
    by_cases ef : v.time = 0
    · simp [mixed,ef,zero_time hv ef,origin,dot]
    have t : Q (diff (scale v.time u) (scale u.time v)) = 0 := by
      rw [h]
      simp [Q,area,diff,dot,sq]
    rw [t] at g
    have z : v.time*u.time*mixed u v = 0 := by omega
    exact (Int.mul_eq_zero.mp z).resolve_left (fun p =>
      (Int.mul_eq_zero.mp p).elim ef et)

theorem different_rays {u v : Mark} (hu : Boundary u) (hv : Boundary v) :
    0 < mixed u v ↔ scale v.time u ≠ scale u.time v := by
  change 0 < mixed u v ↔ ¬ (scale v.time u = scale u.time v)
  have hm := mixed_nonnegative hu hv
  rw [← mixed_zero_iff hu hv]
  omega

theorem timelike_iff (m : Mark) :
    (0 ≤ m.time ∧ 0 < Q m) ↔ ∃ (k : Int) (u v : Mark),
      0 < k ∧ Boundary u ∧ Boundary v ∧ scale v.time u ≠ scale u.time v ∧
      scale k m = join u v := by
  constructor
  · rintro ⟨ht,hq⟩
    obtain ⟨k,u,v,hk,hu,hv,e⟩ := Shell.split (m:=m) ⟨ht,Int.le_of_lt hq⟩
    have g := congrArg Q e
    rw [q_scale,boundary_sum hu hv] at g
    have pos := Int.mul_pos (show 0 < sq k from Int.mul_pos hk hk) hq
    exact ⟨k,u,v,hk,hu,hv,(different_rays hu hv).mp (by omega),e⟩
  · rintro ⟨k,u,v,hk,hu,hv,d,e⟩
    have f := (forward_iff m).mpr ⟨k,u,v,hk,hu,hv,e⟩
    have g := congrArg Q e
    rw [q_scale,boundary_sum hu hv] at g
    have p := (different_rays hu hv).mpr d
    refine ⟨f.1,?_⟩
    have z := f.2
    by_cases h : Q m = 0
    · rw [h,Int.mul_zero] at g
      omega
    · omega

theorem spacelike_rays_iff (m : Mark) :
    Q m < 0 ↔ ∃ (k : Int) (u v : Mark),
      0 < k ∧ Boundary u ∧ Boundary v ∧ scale v.time u ≠ scale u.time v ∧
      scale k m = diff u v := by
  rw [spacelike_iff]
  constructor
  · rintro ⟨k,u,v,hk,hu,hv,p,e⟩
    exact ⟨k,u,v,hk,hu,hv,(different_rays hu hv).mp p,e⟩
  · rintro ⟨k,u,v,hk,hu,hv,d,e⟩
    exact ⟨k,u,v,hk,hu,hv,(different_rays hu hv).mpr d,e⟩

end R2D.Difference
