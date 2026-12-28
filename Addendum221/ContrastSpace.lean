/-
R²D • Four answers and three additive contrasts
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The order of the four cells is 00, 01, 10, 11. Integers allow
differences of counts. Membership in a nonnegative count domain is
checked separately from the additive identities. The coordinate
representation here describes a comparison of counts.
-/
namespace R2D.ContrastSpace

structure Cells where
  u : Int
  v : Int
  w : Int
  z : Int
  deriving DecidableEq, Repr

structure Triple where
  r : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def total (x : Cells) := x.u + x.v + x.w + x.z

def read (x : Cells) : Triple :=
  ⟨x.u+x.v-x.w-x.z, x.u-x.v+x.w-x.z, x.u-x.v-x.w+x.z⟩

def difference (x y : Cells) : Cells :=
  ⟨x.u-y.u, x.v-y.v, x.w-y.w, x.z-y.z⟩

def dot4 (x y : Cells) : Int := x.u*y.u + x.v*y.v + x.w*y.w + x.z*y.z
def dot3 (p q : Triple) : Int := p.r*q.r + p.c*q.c + p.d*q.d

/-- Integer inversion uses a common factor four. -/
theorem recover (x : Cells) :
    let t := total x
    let p := read x
    t+p.r+p.c+p.d = 4*x.u ∧ t+p.r-p.c-p.d = 4*x.v ∧
    t-p.r+p.c-p.d = 4*x.w ∧ t-p.r-p.c+p.d = 4*x.z := by
  dsimp [total,read]
  omega

theorem same_total_read (x y : Cells) (ht : total x = total y) :
    read x = read y ↔ x = y := by
  constructor
  · intro h
    cases x
    cases y
    simp only [read,Triple.mk.injEq] at h
    simp only [total] at ht
    simp only [Cells.mk.injEq]
    omega
  · intro h; rw [h]

/-- Bilinear identity, including the contribution of the total. -/
theorem gram (x y : Cells) :
    4 * dot4 x y = total x * total y + dot3 (read x) (read y) := by
  simp only [dot4,dot3,total,read, Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub]
  omega

private theorem sq (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem square_identity (x : Cells) :
    let p := read x
    4*(x.u^2+x.v^2+x.w^2+x.z^2) = (total x)^2 + (p.r^2+p.c^2+p.d^2) := by
  simp only [sq]
  exact gram x x

theorem difference_read (x y : Cells) :
    total (difference x y) = total x - total y ∧
    read (difference x y) =
      ⟨(read x).r-(read y).r, (read x).c-(read y).c, (read x).d-(read y).d⟩ := by
  simp only [read, total, difference, Triple.mk.injEq]
  omega

theorem fixed_total_distance (x y : Cells) (ht : total x = total y) :
    4*((x.u-y.u)^2+(x.v-y.v)^2+(x.w-y.w)^2+(x.z-y.z)^2) =
      ((read x).r-(read y).r)^2+((read x).c-(read y).c)^2+
      ((read x).d-(read y).d)^2 := by
  have h := square_identity (difference x y)
  dsimp only at h
  rw [(difference_read x y).1, (difference_read x y).2, ht, Int.sub_self] at h
  simpa only [difference, sq, Int.zero_mul, Int.zero_add] using h

/-- Independently signed copies of the three balanced trades. -/
def trade (p : Triple) : Cells :=
  ⟨p.r+p.c+p.d, p.r-p.c-p.d, -p.r+p.c-p.d, -p.r-p.c+p.d⟩

def applyTrade (x : Cells) (p : Triple) : Cells :=
  ⟨x.u+(trade p).u, x.v+(trade p).v, x.w+(trade p).w, x.z+(trade p).z⟩

theorem trade_total_read (p : Triple) :
    total (trade p) = 0 ∧ read (trade p) = ⟨4*p.r,4*p.c,4*p.d⟩ := by
  simp only [total,trade,read,Triple.mk.injEq]
  omega

theorem trade_action (x : Cells) (p : Triple) :
    total (applyTrade x p) = total x ∧
    read (applyTrade x p) = ⟨(read x).r + 4*p.r, (read x).c + 4*p.c, (read x).d + 4*p.d⟩ := by
  simp only [total,applyTrade,trade,read,Triple.mk.injEq]
  omega

theorem independent_trades (x : Cells) (p q : Triple) :
    applyTrade x p = applyTrade x q ↔ p = q := by
  constructor
  · intro h
    have e := congrArg read h
    rw [(trade_action x p).2,(trade_action x q).2] at e
    cases p
    cases q
    simp only [Triple.mk.injEq] at e ⊢
    omega
  · intro h; rw [h]

/-- Every zero-total integer change is in the span after multiplication
by four. The three unit trades need not generate every integer change. -/
theorem span_after_scaling (x : Cells) (ht : total x = 0) :
    trade (read x) = ⟨4*x.u,4*x.v,4*x.w,4*x.z⟩ := by
  unfold total at ht
  simp only [trade, read, Cells.mk.injEq]
  omega

theorem trade_gram (p q : Triple) : dot4 (trade p) (trade q) = 4 * dot3 p q := by
  simp only [trade,dot4,dot3,Int.add_mul,Int.sub_mul,Int.neg_mul,
    Int.mul_add,Int.mul_sub,Int.mul_neg]
  omega

/-- Addendum 218, (218.20). Only the correspondence contrast varies. -/
theorem fixed_margins (x : Cells) (k : Int) :
    applyTrade x ⟨0,0,k⟩ = ⟨x.u+k,x.v-k,x.w-k,x.z+k⟩ ∧
    read (applyTrade x ⟨0,0,k⟩) = ⟨(read x).r,(read x).c,(read x).d+4*k⟩ := by
  simp only [applyTrade,trade,read,Cells.mk.injEq,Triple.mk.injEq]
  omega

/-- Conversely, equal total and fixed separate readings force exactly
one signed integer correspondence trade. -/
theorem only_correspondence (x y : Cells)
    (ht : total x = total y) (hr : (read x).r = (read y).r)
    (hc : (read x).c = (read y).c) :
    y = applyTrade x ⟨0,0,y.u-x.u⟩ := by
  rw [(fixed_margins _ _).1]
  cases x
  cases y
  simp only [total,read,Cells.mk.injEq] at ht hr hc ⊢
  omega

/-- Every fixed integer trade is admissible at a sufficiently large
equal baseline. This concerns endpoint counts only. -/
def admissible (m : Int) (p : Triple) : Prop :=
  let x := applyTrade ⟨m,m,m,m⟩ p
  0 ≤ x.u ∧ 0 ≤ x.v ∧ 0 ≤ x.w ∧ 0 ≤ x.z

theorem available (m : Int) (p : Triple)
    (h : (p.r.natAbs:Int) + p.c.natAbs + p.d.natAbs ≤ m) :
    admissible m p := by
  dsimp [admissible,applyTrade,trade]
  omega

/-- The four vertices are the readings of individual cells. -/
def point (i : Fin 4) : Cells :=
  ⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0,
   if i = 2 then 1 else 0, if i = 3 then 1 else 0⟩

def vertex (i : Fin 4) := read (point i)

def axis (j : Fin 3) : Triple :=
  ⟨if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0⟩

theorem vertex_gram : ∀ i j : Fin 4,
    dot3 (vertex i) (vertex j) = if i = j then 3 else -1 := by decide

theorem orthogonal : ∀ i j : Fin 3,
    dot3 (axis i) (axis j) = (if i = j then 1 else 0) ∧
    dot4 (trade (axis i)) (trade (axis j)) = (if i = j then 4 else 0) := by
  decide

/-- Cleared midpoint coordinates: the pair 00,01 gives the first
positive axis, 00,10 the second, and 00,11 the third. -/
theorem midpoints : ∀ i : Fin 3,
    let v := vertex 0
    let w := vertex i.succ
    let a := axis i
    v.r + w.r = 2*a.r ∧ v.c + w.c = 2*a.c ∧ v.d + w.d = 2*a.d ∧
    ∀ j k : Fin 4, j ≠ k → j ≠ 0 → k ≠ 0 → j ≠ i.succ → k ≠ i.succ →
      (vertex j).r + (vertex k).r = -2*a.r ∧
      (vertex j).c + (vertex k).c = -2*a.c ∧
      (vertex j).d + (vertex k).d = -2*a.d := by
  decide

theorem vertex_axis_projection : ∀ (i : Fin 4) (j : Fin 3),
    let v := vertex i
    let a := axis j
    0 < dot3 v v * dot3 a a ∧ 3 * dot3 v a ^ 2 = dot3 v v * dot3 a a := by
  decide

/-- A single transfer between alternatives is perpendicular to one
contrast axis and has squared projection one half onto each of the others. -/
theorem edge_projections : ∀ i j : Fin 4, i ≠ j →
    let v := read (difference (point i) (point j))
    dot3 v v = 8 ∧
    ((v.r^2,v.c^2,v.d^2) = (0,4,4) ∨
     (v.r^2,v.c^2,v.d^2) = (4,0,4) ∨
     (v.r^2,v.c^2,v.d^2) = (4,4,0)) := by
  decide

/-- Adding a double interchange to a zero-total change isolates one
pairing, with denominators cleared. -/
def swapPairs (j : Fin 3) (x : Cells) : Cells :=
  if j = 0 then ⟨x.v,x.u,x.z,x.w⟩
  else if j = 1 then ⟨x.w,x.z,x.u,x.v⟩
  else ⟨x.z,x.w,x.v,x.u⟩

def component (j : Fin 3) (p : Triple) : Int :=
  if j = 0 then p.r else if j = 1 then p.c else p.d

def add4 (x y : Cells) : Cells :=
  ⟨x.u+y.u,x.v+y.v,x.w+y.w,x.z+y.z⟩

def scale (k : Int) (x : Cells) : Cells :=
  ⟨k*x.u,k*x.v,k*x.w,k*x.z⟩

theorem isolate (x : Cells) (ht : total x = 0) (j : Fin 3) :
    scale 2 (add4 x (swapPairs j x)) =
      scale (component j (read x)) (trade (axis j)) := by
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  unfold total at ht
  rcases cases3 j with e|e|e <;> subst j <;>
    simp [swapPairs,scale,add4,component,read,trade,axis,Cells.mk.injEq] <;> omega

end R2D.ContrastSpace
