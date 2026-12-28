/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Requirements

/-!
Every finite continuation belongs to the comparison, including every
prefix. D is characterized by its universal divisibility property,
without requiring a finite enumeration of paths.
-/
namespace R2D228.Paths
open R2D228.Requirements

structure Step where
  src : Nat
  dst : Nat
  a : Nat
  c : Nat
  ha : 0 < a
  hc : 0 < c

def num : List Step → Nat
  | [] => 1
  | e :: w => e.a * num w

def den : List Step → Nat
  | [] => 1
  | e :: w => e.c * den w

theorem num_pos (w : List Step) : 0 < num w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons e w ih => exact Nat.mul_pos e.ha ih

theorem den_pos (w : List Step) : 0 < den w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons e w ih => exact Nat.mul_pos e.hc ih

theorem num_append (v w : List Step) : num (v++w) = num v * num w := by
  induction v with
  | nil => simp [num]
  | cons e v ih => simp only [List.cons_append,num,ih,Nat.mul_assoc]

theorem den_append (v w : List Step) : den (v++w) = den v * den w := by
  induction v with
  | nil => simp [den]
  | cons e v ih => simp only [List.cons_append,den,ih,Nat.mul_assoc]

inductive Walk (G : List Step) : Nat → Nat → List Step → Prop where
  | nil (x : Nat) : Walk G x x []
  | cons {e : Step} {z : Nat} {w : List Step} :
      e ∈ G → Walk G e.dst z w → Walk G e.src z (e::w)

variable {G : List Step} {x y z b d f : Nat} {v w : List Step}

theorem follows (h : Walk G x y v) (k : Walk G y z w) :
    Walk G x z (v++w) := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

theorem minimum_chain (D : Nat → Nat)
    (h : ∀ e ∈ G, e.c * D e.dst ≤ e.a * D e.src)
    (p : Walk G x y w) : den w * D y ≤ num w * D x := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons he _ ih => exact composition (h _ he) ih

theorem pattern_sign (D : Nat → Nat)
    (h : ∀ e ∈ G, e.c * D e.dst ≤ e.a * D e.src)
    (p : Walk G x y w) (same : D x = D y) (hp : 0 < D x) :
    den w ≤ num w := by
  have a := minimum_chain D h p
  rw [←same] at a
  exact sign hp a

def reducedDen (w : List Step) := den w / Nat.gcd (den w) (num w)
def Fits (b : Nat) (w : List Step) := den w ∣ num w * b
def Viable (G : List Step) (x b : Nat) :=
  0 < b ∧ ∀ z w, Walk G x z w → Fits b w

theorem cancel_coprime {a c b : Nat} (h : Nat.gcd c a = 1)
    (dvd : c ∣ a*b) : c ∣ b := by
  have k := Nat.dvd_gcd (Nat.dvd_mul_right c b) dvd
  rwa [Nat.gcd_mul_right,h,Nat.one_mul] at k

theorem reduced_iff {a c b : Nat} (hc : 0 < c) :
    c ∣ a*b ↔ c / Nat.gcd c a ∣ b := by
  let g := Nat.gcd c a
  have h : Nat.gcd (c/g) (a/g) = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hc
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hc
  have ec : g * (c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ea : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  constructor
  · intro j
    apply cancel_coprime h
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [ec,←Nat.mul_assoc,ea]
  · intro j
    have t := Nat.mul_dvd_mul_left a j
    have u : c ∣ a*(c/g) := by
      obtain ⟨q,eq⟩ := Nat.gcd_dvd_right c a
      refine ⟨q,?_⟩
      calc
        a*(c/g) = (g*q)*(c/g) := by rw [show a = g*q from eq]
        _ = (g*(c/g))*q := by ac_rfl
        _ = c*q := by rw [ec]
    exact Nat.dvd_trans u t

theorem fits_iff : Fits b w ↔ reducedDen w ∣ b := reduced_iff (den_pos w)

theorem least_exists {P : Nat → Prop} (pos : ∀ t, P t → 0 < t)
    (witness : P b) : ∃ m, Minimum P m := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ t, P t ∧ t < b
    · obtain ⟨t,ht,lt⟩ := h
      exact ih t lt ht
    · refine ⟨b,pos b witness,witness,?_⟩
      exact fun t ht => Nat.le_of_not_lt (fun lt => h ⟨t,ht,lt⟩)

theorem least_viable (h : Viable G x b) : ∃ m, Minimum (Viable G x) m :=
  least_exists (fun _ t => t.1) h

theorem common_unit (h : Viable G x b) (k : Viable G x d) :
    Viable G x (Nat.gcd b d) := by
  refine ⟨Nat.gcd_pos_of_pos_left _ h.1,?_⟩
  intro z w p
  exact fits_iff.mpr (Nat.dvd_gcd (fits_iff.mp (h.2 _ _ p)) (fits_iff.mp (k.2 _ _ p)))

theorem viable_iff (least : Minimum (Viable G x) d) :
    Viable G x b ↔ 0 < b ∧ d ∣ b := by
  constructor
  · intro h
    have t := least.2.2 _ (common_unit least.2.1 h)
    exact ⟨h.1,Nat.gcd_eq_left_iff_dvd.mp
      (Nat.le_antisymm (Nat.gcd_le_left _ least.1) t)⟩
  · rintro ⟨hb,h⟩
    exact ⟨hb,fun _ _ p => fits_iff.mpr
      (Nat.dvd_trans (fits_iff.mp (least.2.1.2 _ _ p)) h)⟩

/-- The least viable count is the lcm of the reduced path denominators. -/
theorem common_multiple (least : Minimum (Viable G x) d) (b : Nat) :
    d ∣ b ↔ ∀ z w, Walk G x z w → reducedDen w ∣ b := by
  constructor
  · intro h z w p
    exact Nat.dvd_trans (fits_iff.mp (least.2.1.2 _ _ p)) h
  · intro h
    by_cases hb : b = 0
    · rw [hb]; exact Nat.dvd_zero d
    · exact ((viable_iff least).mp ⟨by omega,fun z w p => fits_iff.mpr (h z w p)⟩).2

/-- Every viable size at the first cut carries to a viable size at the last. -/
theorem carry_path (p : Walk G x y v) :
    Carries (Viable G x) (Viable G y) (num v) (den v) := by
  intro b h
  obtain ⟨u,e⟩ := h.2 _ _ p
  have hu : 0 < u := by
    have t := Nat.mul_pos (num_pos v) h.1
    rw [e] at t
    exact Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left u (den v)) t
  refine ⟨u,⟨hu,?_⟩,e⟩
  intro z w q
  have t := h.2 _ _ (follows p q)
  unfold Fits at t ⊢
  rw [den_append,num_append,Nat.mul_right_comm (num v) (num w) b,e,Nat.mul_assoc,
    Nat.mul_comm u] at t
  exact Nat.dvd_of_mul_dvd_mul_left (den_pos v) t

theorem unit_factor (p : Walk G x y w)
    (m : Minimum (Viable G x) d) (n : Minimum (Viable G y) f) :
    ∃ k, 0 < k ∧ num w*d = den w*(f*k) := by
  obtain ⟨u,hu,e⟩ := carry_path p _ m.2.1
  obtain ⟨h,k,rfl⟩ := (viable_iff n).mp hu
  exact ⟨k,Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left k f) h,e⟩

theorem cycle_whole (p : Walk G x x w) (h : Viable G x b) :
    den w ∣ num w := by
  obtain ⟨m,least⟩ := least_viable h
  obtain ⟨k,_,eq⟩ := unit_factor p least least
  exact ⟨k,Nat.mul_right_cancel least.1 (eq.trans (by ac_rfl))⟩

end R2D228.Paths
