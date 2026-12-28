/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Paths

/-!
Finite directed graphs. Deleting an integer-product cycle preserves
the whole-count test on the unreduced path. The same argument with
inequality in place of divisibility proves the positive-floor version.
-/
namespace R2D228.Cycles
open R2D228.Paths

def Simple (w : List Step) := (w.map Step.src).Nodup
def Test (R : Nat → Nat → Prop) (G : List Step) :=
  ∀ x w, Walk G x x w → Simple w → R (den w) (num w)

def Suffices (R : Nat → Nat → Prop) (v w : List Step) :=
  ∀ t b, R (t*den v) (b*num v) → R (t*den w) (b*num w)

variable {G u v w : List Step} {e f : Step} {x y z : Nat} {R : Nat → Nat → Prop}

theorem prepend (h : Suffices R v w) : Suffices R (e::v) (e::w) := by
  intro t b k
  simp only [num,den,←Nat.mul_assoc] at k ⊢
  exact h _ _ k

theorem drop_cycle (mul : ∀ {p q r s}, R p q → R r s → R (p*r) (q*s))
    (good : R (den u) (num u)) : Suffices R w (u++w) := by
  intro t b h
  rw [den_append,num_append,Nat.mul_left_comm t,Nat.mul_left_comm b]
  exact mul good h

theorem split_at (p : Walk G x z (u++f::w)) :
    Walk G x f.src u ∧ Walk G f.src z (f::w) := by
  induction u generalizing x with
  | nil =>
    cases p with
    | cons h k => exact ⟨.nil _,.cons h k⟩
  | cons e u ih =>
    cases p with
    | cons h k =>
      obtain ⟨left,right⟩ := ih k
      exact ⟨.cons h left,right⟩

theorem separate (h : Simple (u++f::w)) (e : Step) (eq : f.src = e.src) :
    Simple (e::u) ∧ Simple (f::w) := by
  unfold Simple List.Nodup at *
  rw [List.map_append,List.pairwise_append] at h
  refine ⟨List.nodup_cons.mpr ⟨?_,h.1⟩,h.2.1⟩
  intro mem
  have ne := h.2.2 _ mem f.src (by simp)
  exact ne eq.symm

theorem reduce_path (mul : ∀ {p q r s}, R p q → R r s → R (p*r) (q*s))
    (rule : Test R G) (p : Walk G x z w) :
    ∃ v, Walk G x z v ∧ Simple v ∧ Suffices R v w := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp [Simple],fun _ _ h => h⟩
  | @cons e z w he _ ih =>
    obtain ⟨v,q,s,h⟩ := ih
    have lift := prepend (e:=e) h
    by_cases repeated : e.src ∈ v.map Step.src
    · obtain ⟨f,hf,eq⟩ := List.mem_map.mp repeated
      obtain ⟨u,t,rfl⟩ := List.append_of_mem hf
      obtain ⟨left,right⟩ := split_at q
      obtain ⟨s₁,s₂⟩ := separate s e eq
      rw [eq] at left
      have cyc := rule _ _ (.cons he left) s₁
      rw [eq] at right
      exact ⟨f::t,right,s₂,fun j b l => lift j b (drop_cycle (w:=f::t) mul cyc j b l)⟩
    · exact ⟨e::v,.cons he q,List.nodup_cons.mpr ⟨repeated,s⟩,lift⟩

theorem walk_edges (p : Walk G x z w) : ∀ e ∈ w, e ∈ G := by
  induction p with
  | nil => simp
  | cons he _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl|k
    · exact he
    · exact ih e k

/-- Each source occurs at most once, so the denominator divides the
product taken over *all* allowed edges. -/
theorem simple_den (s : Simple w) (h : ∀ e ∈ w, e ∈ G) : den w ∣ den G := by
  induction w generalizing G with
  | nil => exact Nat.one_dvd _
  | cons e w ih =>
    obtain ⟨v,u,rfl⟩ := List.append_of_mem (h e (by simp))
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp s
    have sub : ∀ d ∈ w, d ∈ v++u := by
      intro d hd
      have t := h d (by simp [hd])
      rw [List.mem_append,List.mem_cons] at t
      rcases t with k|rfl|k
      · exact List.mem_append.mpr (.inl k)
      · exact False.elim (absent (List.mem_map_of_mem hd))
      · exact List.mem_append.mpr (.inr k)
    have j := Nat.mul_dvd_mul_left e.c (ih tail sub)
    rw [den_append,den,den,Nat.mul_left_comm (den v),←den_append]
    exact j

theorem all_simple_suffice (mul : ∀ {p q r s}, R p q → R r s → R (p*r) (q*s))
    (rule : Test R G) (b : Nat)
    (base : ∀ y v, Walk G x y v → Simple v → R (den v) (num v*b))
    (p : Walk G x z w) : R (den w) (num w*b) := by
  obtain ⟨v,q,s,h⟩ := reduce_path mul rule p
  have t := base _ _ q s
  rw [Nat.mul_comm (num v)] at t
  have r := h 1 b (by simpa using t)
  rwa [Nat.one_mul,Nat.mul_comm b] at r

theorem whole_from_simple (rule : Test (· ∣ ·) G) (x : Nat) : Viable G x (den G) := by
  refine ⟨den_pos G,?_⟩
  intro z w p
  apply all_simple_suffice (R:=(· ∣ ·)) Nat.mul_dvd_mul rule _ _ p
  exact fun _ _ q s => Nat.dvd_trans (simple_den s (walk_edges q)) (Nat.dvd_mul_left _ _)

theorem whole_iff : (∀ x, ∃ b, Viable G x b) ↔ Test (· ∣ ·) G := by
  constructor
  · intro h x w p _
    obtain ⟨b,hb⟩ := h x
    exact cycle_whole p hb
  · exact fun h x => ⟨_,whole_from_simple h x⟩

/-- A lower bound alone. The start bound is integral, and all intermediate
sizes can be rational. Positive real start bounds could also be rounded up. -/
def Floor (G : List Step) (x b : Nat) :=
  0 < b ∧ ∀ y w, Walk G x y w → den w ≤ num w * b

theorem powers (p : Walk G x x w) (n : Nat) :
    ∃ v, Walk G x x v ∧ num v = num w ^ n ∧ den v = den w ^ n := by
  induction n with
  | zero => exact ⟨[],.nil _,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,h,s,t⟩ := ih
    refine ⟨v++w,follows h p,?_,?_⟩
    · rw [num_append,s,Nat.pow_succ]
    · rw [den_append,t,Nat.pow_succ]

theorem power_gap {a c : Nat} (lt : a < c) (n : Nat) :
    (a+n)*a^n ≤ a*c^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (a+(n+1))*a^(n+1) = ((a+n+1)*a)*a^n := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((a+n)*(a+1))*a^n := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
        omega
      _ = ((a+n)*a^n)*(a+1) := by ac_rfl
      _ ≤ (a*c^n)*c := Nat.mul_le_mul ih lt
      _ = a*c^(n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

/-- If the powers of a fixed ratio can be bounded above by one
positive integer, then its numerator cannot exceed its denominator. -/
theorem upper_bound {a c k : Nat} (cp : 0 < c)
    (h : ∀ n : Nat, a^n ≤ c^n*k) : a ≤ c := by
  apply Nat.le_of_not_gt
  intro lt
  let n := c*k
  have t := Nat.le_trans (power_gap lt n) (Nat.mul_le_mul_left c (h n))
  rw [Nat.mul_left_comm c (c^n),Nat.mul_comm (c^n)] at t
  have u := Nat.le_of_mul_le_mul_right t (Nat.pow_pos cp)
  dsimp [n] at u
  omega

theorem bounded_both {a c low high : Nat} (ap : 0 < a) (cp : 0 < c)
    (h : ∀ n : Nat, a^n ≤ c^n*high) (g : ∀ n : Nat, c^n ≤ a^n*low) : a = c :=
  Nat.le_antisymm (upper_bound cp h) (upper_bound ap g)

theorem floor_cycle {b : Nat} (p : Walk G x x w) (h : Floor G x b) :
    den w ≤ num w := by
  apply upper_bound (k:=b) (num_pos w)
  intro n
  obtain ⟨v,hv,s,t⟩ := powers p n
  have l := h.2 _ _ hv
  rwa [s,t] at l

theorem floor_from_simple (rule : Test (· ≤ ·) G) (x : Nat) : Floor G x (den G) := by
  refine ⟨den_pos G,?_⟩
  intro z w p
  apply all_simple_suffice (R:=(· ≤ ·)) Nat.mul_le_mul rule _ _ p
  exact fun _ _ q s => Nat.le_trans (Nat.le_of_dvd (den_pos G) (simple_den s (walk_edges q)))
    (Nat.le_mul_of_pos_left _ (num_pos _))

theorem floor_iff : (∀ x, ∃ b, Floor G x b) ↔ Test (· ≤ ·) G := by
  constructor
  · intro h x w p _
    obtain ⟨b,hb⟩ := h x
    exact floor_cycle p hb
  · exact fun h x => ⟨_,floor_from_simple h x⟩

end R2D228.Cycles
