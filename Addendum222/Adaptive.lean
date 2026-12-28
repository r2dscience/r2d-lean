/-
Copyright © 2026 Josh E. Baker. All rights reserved.
Selecting a third station after the two endpoint records are given.
-/
import Std
namespace R2D.Adaptive

abbrev Mark := Int × Int
def inside (lo hi : Int) (p : Mark) : Prop := lo ≤ p.2 ∧ p.2 ≤ hi
def code (lo hi : Int) (p : Mark) : Int := (hi-lo+1)*p.1 + p.2

theorem dominant {lo hi : Int} {p q : Mark} (hp : inside lo hi p)
    (hq : inside lo hi q) (lt : p.1 < q.1) :
    code lo hi p < code lo hi q := by
  unfold code
  unfold inside at *
  have e := Int.mul_le_mul_of_nonneg_left (show p.1+1 ≤ q.1 by omega)
    (show 0 ≤ hi-lo+1 by omega)
  rw [Int.mul_add,Int.mul_one] at e
  omega

theorem recover {lo hi : Int} {p q : Mark} (hp : inside lo hi p)
    (hq : inside lo hi q) (e : code lo hi p = code lo hi q) : p=q := by
  have a := fun h => dominant hp hq h
  have b := fun h => dominant hq hp h
  have ef : p.1 = q.1 := by omega
  unfold code at e
  rw [ef] at e
  exact Prod.ext ef (by omega)

def decode (lo hi v : Int) : Mark :=
  ((v-lo)/(hi-lo+1),lo + (v-lo)%(hi-lo+1))

theorem decoder {lo hi : Int} {p : Mark} (hp : inside lo hi p) :
    decode lo hi (code lo hi p) = p := by
  unfold inside at hp
  let v := code lo hi p
  let k := hi-lo+1
  have hk : 0 < k := by unfold k; omega
  have bound : inside lo hi (decode lo hi v) := by
    have h₁ := Int.emod_nonneg (v-lo) (show k ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos (v-lo) hk
    simp only [inside,decode]
    unfold k at h₁ h₂
    omega
  apply recover bound hp
  change k*((v-lo)/k) + (lo+(v-lo)%k) = v
  have e := Int.emod_add_ediv (v-lo) k
  omega

theorem read_back {lo hi : Int} {s : List Mark} (valid : ∀ p ∈ s, inside lo hi p) :
    (s.map (code lo hi)).map (decode lo hi) = s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [List.map_cons]
    rw [decoder (valid p (by simp)),ih (fun x hx => valid x (by simp [hx]))]

theorem unsorted {lo hi : Int} {s t : List Mark}
    (hs : ∀ p ∈ s, inside lo hi p) (ht : ∀ p ∈ t, inside lo hi p)
    (e : (s.map (code lo hi)).Perm (t.map (code lo hi))) : s.Perm t := by
  have r := e.map (decode lo hi)
  rwa [read_back hs,read_back ht] at r

theorem station {lo hi : Int} (h : lo ≤ hi) (p : Mark) :
    0 < hi-lo+1 ∧ (hi-lo+2)*p.1 - (p.1-p.2) = code lo hi p := by
  constructor
  · omega
  · simp only [code,Int.add_mul,Int.one_mul,Int.mul_comm (2:Int)]
    omega

end R2D.Adaptive
