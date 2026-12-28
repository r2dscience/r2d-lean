/-
R²D • Reversible comparison of four-cell records
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A and B are compared against the common reference E = (m,m,m,m).
The two completing records U,V have a fixed combined count. A signed
imbalance is read only after the two equations for their counts have
been specified. Nonnegativity and equal totals are tested separately.
-/

namespace R2D.Closure

structure Record where
  u : Int
  v : Int
  w : Int
  z : Int
  deriving DecidableEq, Repr

def add (A B : Record) : Record := ⟨A.u+B.u,A.v+B.v,A.w+B.w,A.z+B.z⟩
def sub (A B : Record) : Record := ⟨A.u-B.u,A.v-B.v,A.w-B.w,A.z-B.z⟩
def E (m : Int) : Record := ⟨m,m,m,m⟩
def total (A : Record) : Int := A.u+A.v+A.w+A.z
def Nonnegative (A : Record) : Prop := 0 ≤ A.u ∧ 0 ≤ A.v ∧ 0 ≤ A.w ∧ 0 ≤ A.z

def Test (m : Int) (A B U V : Record) : Prop :=
  add A U = add B (E m) ∧ add B V = add A (E m)

def Within (m : Int) (d : Record) : Prop :=
  (d.u.natAbs : Int) ≤ m ∧ (d.v.natAbs : Int) ≤ m ∧
  (d.w.natAbs : Int) ≤ m ∧ (d.z.natAbs : Int) ≤ m

/-- The equations determine both completing records, with no hypothesis
    on the signs or totals of the four input counts. -/
theorem test_iff (m : Int) (A B U V : Record) :
    Test m A B U V ↔ U = add (E m) (sub B A) ∧ V = sub (E m) (sub B A) := by
  cases U
  cases V
  simp only [Test,add,sub,E,Record.mk.injEq]
  omega

theorem completes (m : Int) (A B : Record) :
    Test m A B (add (E m) (sub B A)) (sub (E m) (sub B A)) :=
  (test_iff _ _ _ _ _).mpr ⟨rfl,rfl⟩

theorem unique {m : Int} {A B U V U' V' : Record}
    (h : Test m A B U V) (h' : Test m A B U' V') : U = U' ∧ V = V' := by
  rw [test_iff] at h h'
  exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

theorem combined {m : Int} {A B U V : Record} (h : Test m A B U V) :
    add U V = add (E m) (E m) := by
  obtain ⟨rfl,rfl⟩ := (test_iff _ _ _ _ _).mp h
  simp only [add,sub,E,Record.mk.injEq]
  omega

theorem totals {m : Int} {A B U V : Record} (h : Test m A B U V) :
    (total U = 4*m ∧ total V = 4*m) ↔ total A = total B := by
  obtain ⟨rfl,rfl⟩ := (test_iff _ _ _ _ _).mp h
  simp only [add,sub,E,total]
  omega

theorem nonnegative_iff {m : Int} {A B U V : Record} (h : Test m A B U V) :
    (Nonnegative U ∧ Nonnegative V) ↔ Within m (sub B A) := by
  obtain ⟨rfl,rfl⟩ := (test_iff _ _ _ _ _).mp h
  simp only [Nonnegative,add,sub,E,Within]
  omega

theorem feasible_iff (m : Int) (A B : Record) :
    (∃ U V, Test m A B U V ∧ Nonnegative U ∧ Nonnegative V ∧
      total U = 4*m ∧ total V = 4*m) ↔
    total A = total B ∧ Within m (sub B A) := by
  constructor
  · rintro ⟨_,_,h,hu,hv,ht⟩
    exact ⟨(totals h).mp ht,(nonnegative_iff h).mp ⟨hu,hv⟩⟩
  · rintro ⟨ht,hw⟩
    have h := completes m A B
    obtain ⟨hu,hv⟩ := (nonnegative_iff h).mpr hw
    exact ⟨_,_,h,hu,hv,(totals h).mpr ht⟩

theorem common_addition (m : Int) (A B U V W : Record) :
    Test m (add A W) (add B W) U V ↔ Test m A B U V := by
  simp only [Test,add,E,Record.mk.injEq]
  omega

theorem reversal (m : Int) (A B U V : Record) :
    Test m B A V U ↔ Test m A B U V := and_comm

/-- Two completed comparisons compose when reference counts add.
    This direction makes no assertion of split feasibility. -/
theorem compose {m n : Int} {A B C U V U' V' : Record}
    (h : Test m A B U V) (k : Test n B C U' V') :
    Test (m+n) A C (add U U') (add V V') := by
  simp only [Test,add,E,Record.mk.injEq] at h k ⊢
  omega

abbrev Triple := Int × Int × Int

def coords (h : Record) : Triple := (h.u+h.v,h.u+h.w,h.u+h.z)

def contrasts (h : Record) : Triple :=
  (h.u+h.v-h.w-h.z,h.u-h.v+h.w-h.z,h.u-h.v-h.w+h.z)

def recover (x y z : Int) : Record :=
  let u := (x+y+z) / 2
  ⟨u,x-u,y-u,z-u⟩

theorem twice {h : Record} (ht : total h = 0) :
    contrasts h = (2*(coords h).1,2*(coords h).2.1,2*(coords h).2.2) := by
  simp only [total,contrasts,coords,Prod.mk.injEq] at ht ⊢
  omega

theorem parity {h : Record} (ht : total h = 0) :
    ((coords h).1 + (coords h).2.1 + (coords h).2.2) % 2 = 0 := by
  simp only [total,coords] at ht ⊢
  omega

theorem inverse {h : Record} (ht : total h = 0) :
    recover (coords h).1 (coords h).2.1 (coords h).2.2 = h := by
  cases h
  simp only [total,coords,recover,Record.mk.injEq] at ht ⊢
  omega

theorem recover_iff (x y z : Int) :
    (total (recover x y z) = 0 ∧ coords (recover x y z) = (x,y,z)) ↔
    (x+y+z) % 2 = 0 := by
  simp only [recover,total,coords,Prod.mk.injEq]
  omega

theorem unique_record_iff (x y z : Int) :
    (∃ h : Record, total h = 0 ∧ coords h = (x,y,z) ∧
       ∀ g : Record, total g = 0 → coords g = (x,y,z) → g = h) ↔
    (x+y+z) % 2 = 0 := by
  constructor
  · rintro ⟨h,ht,hc,_⟩
    have hp := parity ht
    rwa [hc] at hp
  · intro hp
    obtain ⟨ht,hc⟩ := (recover_iff x y z).mpr hp
    refine ⟨_,ht,hc,?_⟩
    intro g hg he
    have hi := inverse hg
    rw [he] at hi
    exact hi.symm

/-- The coordinate bound imposed by nonnegative completion is exactly
    the octahedral bound on the three half-contrasts. -/
def budget (c : Triple) : Int :=
  (c.1.natAbs : Int) + (c.2.1.natAbs : Int) + (c.2.2.natAbs : Int)

theorem octahedron (m : Int) {h : Record} (ht : total h = 0) :
    Within m h ↔ budget (coords h) ≤ 2*m := by
  simp only [Within,budget,coords,total] at ht ⊢
  omega

theorem total_difference (A B : Record) :
    total (sub B A) = total B - total A := by
  simp only [total,sub]
  omega

/-- The projected comparison for two specified endpoints. -/
theorem budget_iff (m : Int) (A B : Record) (hab : total A = total B) :
    (∃ U V, Test m A B U V ∧ Nonnegative U ∧ Nonnegative V ∧
      total U = 4*m ∧ total V = 4*m) ↔ budget (coords (sub B A)) ≤ 2*m := by
  have ht : total (sub B A) = 0 := by rw [total_difference,hab,Int.sub_self]
  rw [feasible_iff,octahedron m ht,and_iff_right hab]

/-- No further holes. For every allowed triple the reference itself
    can serve as A, with B equal to the forward completion U. -/
theorem full_domain (m x y z : Int) :
    (∃ A B U V : Record, Test m A B U V ∧
      Nonnegative A ∧ Nonnegative B ∧ Nonnegative U ∧ Nonnegative V ∧
      total A = 4*m ∧ total B = 4*m ∧ total U = 4*m ∧ total V = 4*m ∧
      coords (sub B A) = (x,y,z)) ↔
    (x+y+z) % 2 = 0 ∧ budget (x,y,z) ≤ 2*m := by
  constructor
  · rintro ⟨A,B,U,V,h,_,_,hu,hv,ta,tb,tu,tv,hc⟩
    have ht : total (sub B A) = 0 := by rw [total_difference,ta,tb,Int.sub_self]
    have hp := parity ht
    have hq := (budget_iff m A B (ta.trans tb.symm)).mp ⟨U,V,h,hu,hv,tu,tv⟩
    rw [hc] at hp hq
    exact ⟨hp,hq⟩
  · rintro ⟨hp,hq⟩
    let d := recover x y z
    have hd : total d = 0 ∧ coords d = (x,y,z) := (recover_iff x y z).mpr hp
    have hm : 0 ≤ m := by
      simp only [budget] at hq
      omega
    let B := add (E m) d
    have hA : Nonnegative (E m) := ⟨hm,hm,hm,hm⟩
    have tA : total (E m) = 4*m := by simp only [total,E]; omega
    have he : sub B (E m) = d := by
      simp only [B,add,sub,E]
      cases d
      simp only [Record.mk.injEq]
      omega
    have tB : total B = 4*m := by
      have ht := total_difference (E m) B
      rw [he,hd.1,tA] at ht
      omega
    have hc : coords (sub B (E m)) = (x,y,z) := by rw [he,hd.2]
    rw [← hc] at hq
    obtain ⟨U,V,h,hu,hv,tu,tv⟩ := (budget_iff m (E m) B (tA.trans tB.symm)).mpr hq
    have e := ((test_iff _ _ _ _ _).mp h).1
    rw [he] at e
    have hB : Nonnegative B := by rw [e] at hu; exact hu
    exact ⟨E m,B,U,V,h,hA,hB,hu,hv,tA,tB,tu,tv,hc⟩

end R2D.Closure
