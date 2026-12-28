/-
Copyright © 2026 Josh E. Baker. All rights reserved.
Signed depth from complementary completion counts.
-/
import Std

namespace R2D.Fiber

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos i) ih

def F (i : Int) := fac i.toNat

theorem F_step {i : Int} (hi : 0 ≤ i) : F (i+1) = (i+1).toNat * F i := by
  unfold F
  rw [show (i+1).toNat = i.toNat+1 by omega]
  rfl

def cell (m a : Int) := F (m+a) * F (m-a)

theorem cell_pos (m a : Int) : 0 < cell m a :=
  Nat.mul_pos (fac_pos _) (fac_pos _)

theorem cell_even (m a : Int) : cell m (-a) = cell m a := by
  unfold cell
  rw [show m + -a = m-a by omega, show m - -a = m+a by omega,Nat.mul_comm]

/-- The two outward factorial increments paired with their opposite decrements. -/
theorem pair_step {m a b : Int} (ha : -m ≤ a) (hb : -m ≤ b)
    (ha' : a < m) (hb' : b < m) (hs : 0 ≤ a+b) :
    cell m a * cell m b < cell m (a+1) * cell m (b+1) := by
  let base := F (m+a) * F (m-(a+1)) * F (m+b) * F (m-(b+1))
  have bp : 0 < base :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)) (fac_pos _)
  have eqOld : cell m a * cell m b = ((m-b).toNat * (m-a).toNat) * base := by
    have dec (c : Int) (h : c < m) : F (m-c) = (m-c).toNat * F (m-(c+1)) := by
      have t := F_step (i := m-(c+1)) (by omega)
      rwa [show m-(c+1)+1 = m-c by omega] at t
    unfold cell base
    rw [dec a ha',dec b hb']
    ac_rfl
  have eqNew : cell m (a+1) * cell m (b+1) =
      ((m+a+1).toNat * (m+b+1).toNat) * base := by
    unfold cell base
    rw [show m+(a+1)=m+a+1 by omega, show m+(b+1)=m+b+1 by omega,
        F_step (i:=m+a) (by omega), F_step (i:=m+b) (by omega)]
    ac_rfl
  rw [eqOld,eqNew]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)) bp

/-- Group the two cells moving outward together. -/
def block (m u z : Int) := cell m ((z+u)/2) * cell m ((z-u)/2)

theorem block_pos (m u z : Int) : 0 < block m u z :=
  Nat.mul_pos (cell_pos _ _) (cell_pos _ _)

theorem block_even {m u z : Int} (hp : (z+u)%2=0) :
    block m u (-z) = block m u z := by
  unfold block
  rw [show (-z+u)/2 = -((z-u)/2) by omega,
      show (-z-u)/2 = -((z+u)/2) by omega,cell_even,cell_even,Nat.mul_comm]

theorem block_step {m u z : Int} (hp : (z+u)%2=0) (hz : 0 ≤ z)
    (hp' : z+2+u ≤ 2*m) (hm' : z+2-u ≤ 2*m) :
    block m u z < block m u (z+2) := by
  unfold block
  rw [show (z+2+u)/2=(z+u)/2+1 by omega, show (z+2-u)/2=(z-u)/2+1 by omega]
  exact pair_step (by omega) (by omega) (by omega) (by omega) (by omega)

def denom (m x y z : Int) := block m (x+y) z * block m (x-y) z

/-- The exact factorial denominator of the two complementary half records. -/
theorem denom_cells {m x y z : Int} (hp : (x+y+z)%2=0) :
    let a := (x+y+z)/2
    denom m x y z = cell m a * cell m (x-a) * cell m (y-a) * cell m (z-a) := by
  dsimp only [denom,block]
  rw [show (z+(x+y))/2=(x+y+z)/2 by omega,show (z-(x+y))/2=z-(x+y+z)/2 by omega,
    show (z+(x-y))/2= -(y-(x+y+z)/2) by omega,
    show (z-(x-y))/2= -(x-(x+y+z)/2) by omega,cell_even,cell_even]
  ac_rfl

def Valid (m x y z : Int) : Prop :=
  (x+y+z)%2=0 ∧ (x.natAbs : Int)+y.natAbs+z.natAbs ≤ 2*m

theorem denom_even {m x y z : Int} (h : Valid m x y z) :
    denom m x y (-z) = denom m x y z := by
  unfold denom
  obtain ⟨hp,_⟩ := h
  rw [block_even (m:=m) (u:=x+y) (z:=z) (by omega),
      block_even (m:=m) (u:=x-y) (z:=z) (by omega)]

theorem denom_step {m x y z : Int} (hz : 0 ≤ z) (h : Valid m x y (z+2)) :
    denom m x y z < denom m x y (z+2) := by
  obtain ⟨hp,hw⟩ := h
  have h1 := block_step (m:=m) (u:=x+y) (z:=z) (by omega) hz (by omega) (by omega)
  have h2 := block_step (m:=m) (u:=x-y) (z:=z) (by omega) hz (by omega) (by omega)
  exact Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt h2) (block_pos _ _ _)

theorem denom_strict_nonneg {m x y z w : Int} (hz : 0 ≤ z) (hlt : z < w)
    (h : Valid m x y z) (g : Valid m x y w) :
    denom m x y z < denom m x y w := by
  have aux (n : Nat) (hd : w-z = ((n:Nat):Int)) :
      denom m x y z < denom m x y w := by
    induction n using Nat.strongRecOn generalizing w with
    | ind n ih =>
      by_cases e : w = z+2
      · subst w
        exact denom_step hz g
      have h' : Valid m x y (w-2) := by
        unfold Valid at h g ⊢
        constructor <;> omega
      have hs : denom m x y (w-2) < denom m x y w := by
        have ge : 0 ≤ w-2 := by unfold Valid at h g; omega
        have he := denom_step ge (m:=m) (x:=x) (y:=y) (by simpa using g)
        simpa using he
      have ht : z < w-2 := by unfold Valid at h g; omega
      exact Nat.lt_trans (ih (n-2) (by omega) ht h' (by omega)) hs
  exact aux (w-z).toNat (by omega)

theorem valid_mirror {m x y z : Int} (h : Valid m x y z) : Valid m x y (-z) := by
  unfold Valid at *
  constructor <;> omega

theorem valid_abs {m x y z : Int} (h : Valid m x y z) :
    Valid m x y z.natAbs ∧ denom m x y z.natAbs = denom m x y z := by
  rcases show (z.natAbs : Int) = z ∨ (z.natAbs : Int) = -z by omega with he|he
  · rw [he]
    exact ⟨h,rfl⟩
  · rw [he]
    exact ⟨valid_mirror h,denom_even h⟩

theorem denom_strict {m x y z w : Int} (h : Valid m x y z) (g : Valid m x y w)
    (hlt : z.natAbs < w.natAbs) : denom m x y z < denom m x y w := by
  obtain ⟨h',e⟩ := valid_abs h
  obtain ⟨g',f⟩ := valid_abs g
  rw [← e,← f]
  exact denom_strict_nonneg (by omega) (by omega) h' g'

theorem denom_same_iff {m x y z w : Int} (h : Valid m x y z) (g : Valid m x y w) :
    denom m x y z = denom m x y w ↔ w = z ∨ w = -z := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy z.natAbs w.natAbs with hk|hk|hk
    · have := denom_strict h g hk
      omega
    · omega
    · have := denom_strict g h hk
      omega
  · rintro (rfl|rfl)
    · rfl
    · exact (denom_even h).symm

/-- Exact specification by clearing the factorial denominator. -/
structure Counts (m x y : Int) (W : Int → Nat) : Prop where
  inside : ∀ {z}, Valid m x y z → W z * denom m x y z = fac (4*m).toNat ^ 2
  outside : ∀ {z}, ¬ Valid m x y z → W z = 0

variable {m x y z w : Int} {W : Int → Nat}

theorem W_pos (C : Counts m x y W) (h : Valid m x y z) : 0 < W z := by
  have hg : 0 < W z * denom m x y z := by
    rw [C.inside h]
    exact Nat.pow_pos (fac_pos _)
  rw [Nat.mul_comm] at hg
  exact Nat.pos_of_mul_pos_left hg

theorem W_flip (C : Counts m x y W) (z : Int) : W (-z) = W z := by
  by_cases h : Valid m x y z
  · have e := C.inside (valid_mirror h)
    rw [denom_even h,← C.inside h] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (block_pos _ _ _) (block_pos _ _ _)) e
  · rw [C.outside h, C.outside (z:=-z) (fun hh => h (by simpa using valid_mirror hh))]

theorem W_strict (C : Counts m x y W) (h : Valid m x y z)
    (hlt : z.natAbs < w.natAbs) : W w < W z := by
  by_cases g : Valid m x y w
  · have ht := Nat.mul_lt_mul_of_pos_left (denom_strict h g hlt) (W_pos C g)
    rw [C.inside g, ← C.inside h] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  · rw [C.outside g]
    exact W_pos C h

theorem W_same_iff (C : Counts m x y W) (h : Valid m x y z) (g : Valid m x y w) :
    W z = W w ↔ w = z ∨ w = -z := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy z.natAbs w.natAbs with hk|hk|hk
    · have := W_strict C h hk
      omega
    · omega
    · have := W_strict C g hk
      omega
  · rintro (rfl|rfl)
    · rfl
    · exact (W_flip C z).symm

theorem sign_pos (C : Counts m x y W) (h : Valid m x y z) (hz : 0 < z) :
    W (z+2) < W (z-2) := by
  have g : Valid m x y (z-2) := by
    unfold Valid at *
    constructor <;> omega
  exact W_strict C g (by omega)

theorem sign_neg (C : Counts m x y W) (h : Valid m x y z) (hz : z < 0) :
    W (z-2) < W (z+2) := by
  have g : Valid m x y (z+2) := by
    unfold Valid at *
    constructor <;> omega
  exact W_strict C g (by omega)

theorem sign_zero (C : Counts m x y W) (h : Valid m x y z) :
    W (z-2) = W (z+2) ↔ z = 0 := by
  constructor
  · intro e
    by_cases pos : 0 < z
    · have := sign_pos C h pos
      omega
    by_cases neg : z < 0
    · have := sign_neg C h neg
      omega
    omega
  · intro e
    subst z
    exact W_flip C 2

/-- Two labelled count readings suffice, with zero outside the admissible set. -/
theorem signed_injective (C : Counts m x y W) (h : Valid m x y z) (g : Valid m x y w) :
    (W z = W w ∧ W (z-2) = W (w-2)) ↔ z = w := by
  constructor
  · rintro ⟨e,f⟩
    rcases (W_same_iff C h g).mp e with he|he
    · exact he.symm
    · rw [he,show -z-2= -(z+2) by omega,W_flip C] at f
      have := (sign_zero C h).mp f
      omega
  · rintro rfl
    exact ⟨rfl,rfl⟩

end R2D.Fiber
