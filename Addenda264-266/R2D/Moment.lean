import Std

/-!
# Addendum 266. The elementary moment bound

Use a common denominator b for spectral values a/b. Clearing denominators
avoids rounding. The resolvent bound itself is an explicit hypothesis.
-/

namespace R2D.Moment

/-- One step of the estimate, with the gap written as b − a. -/
theorem step (a b n : Nat) (h : a ≤ b) :
    a * (b + (n+1)*(b-a)) ≤ b * (b + n*(b-a)) := by
  let x := b + n*(b-a)
  have hx : a ≤ x := by unfold x; omega
  calc
    _ = a*x + a*(b-a) := by
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mul_add]
    _ ≤ a*x + x*(b-a) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _
    _ = b*x := by
      rw [Nat.mul_comm x, ← Nat.add_mul, Nat.add_sub_of_le h]

/-- For λ = a/b in [0,1], λ^n (1 + n(1−λ)) ≤ 1 after clearing
denominators. The integer statement holds even when b = 0. -/
theorem pointwise (a b n : Nat) (h : a ≤ b) :
    a^n * ((n+1)*b - n*a) ≤ b^(n+1) := by
  rw [Nat.succ_mul, Nat.add_comm (n*b),
      Nat.add_sub_assoc (Nat.mul_le_mul_left n h), ← Nat.mul_sub_left_distrib]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = a^n * (a * (b + (n+1)*(b-a))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a^n * (b * (b + n*(b-a))) := Nat.mul_le_mul_left _ (step a b n h)
      _ = b * (a^n * (b + n*(b-a))) := Nat.mul_left_comm _ _ _
      _ ≤ b * b^(n+1) := Nat.mul_le_mul_left b ih
      _ = b^(n.succ+1) := Nat.pow_succ'.symm

/-- A positive common scale D makes the resolvent contributions integral. -/
def ExactScale (A : List Nat) (b n D : Nat) : Prop :=
  ∀ a ∈ A, a ≤ b ∧ ((n+1)*b - n*a) ∣ D*b

/-- A suitable positive scale exists for every finite list of rational
spectral values in the unit interval. Use a product of denominators. -/
theorem exists_scale (A : List Nat) (b n : Nat) (hb : 0 < b)
    (rangeA : ∀ a ∈ A, a ≤ b) : ∃ D, 0 < D ∧ ExactScale A b n D := by
  induction A with
  | nil => exact ⟨1, by decide, by simp [ExactScale]⟩
  | cons a rest ih =>
    obtain ⟨D, pos, hs⟩ := ih (fun t h => rangeA t (List.mem_cons_of_mem _ h))
    have hd : 0 < (n+1)*b - n*a := by
      have hmul := Nat.mul_le_mul_left n (rangeA a (by simp))
      rw [Nat.succ_mul]
      omega
    refine ⟨((n+1)*b - n*a)*D, Nat.mul_pos hd pos, ?_⟩
    intro t ht
    refine ⟨rangeA t ht, ?_⟩
    rw [Nat.mul_assoc]
    rcases List.mem_cons.mp ht with h | h
    · subst t
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (hs t h).2 _

/-- D times the scaled resolvent b/((n+1)b−na) at a. -/
def scaledTerm (b n D a : Nat) : Nat := (D*b) / ((n+1)*b - n*a)

def powerSum (A : List Nat) (n : Nat) : Nat :=
  (A.map (fun a => a^n)).sum

def scaledSum (A : List Nat) (b n D : Nat) : Nat :=
  (A.map (scaledTerm b n D)).sum

theorem term_bound (a b n D : Nat) (hb : 0 < b) (h : a ≤ b)
    (hd : ((n+1)*b - n*a) ∣ D*b) :
    D * a^n ≤ b^n * scaledTerm b n D a := by
  have pos : 0 < (n+1)*b - n*a := by
    have hmul := Nat.mul_le_mul_left n h
    rw [Nat.succ_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc, Nat.mul_assoc (b^n), scaledTerm, Nat.div_mul_cancel hd]
  calc
    _ ≤ D * b^(n+1) := Nat.mul_le_mul_left D (pointwise a b n h)
    _ = b^n * (D*b) := by rw [Nat.pow_succ, Nat.mul_left_comm]

theorem sum_bound (A : List Nat) (b n D : Nat) (hb : 0 < b) (hs : ExactScale A b n D) :
    D * powerSum A n ≤ b^n * scaledSum A b n D := by
  unfold powerSum scaledSum
  induction A with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha,hd⟩ := hs a (by simp)
    have ht : ExactScale rest b n D :=
      fun t h => hs t (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.mul_add (b^n)]
    exact Nat.add_le_add (term_bound a b n D hb ha hd) (ih ht)

/-- If the scaled resolvent sum is at most D·V/√(n+1) in squared form,
the moment sum is at most V·b^n/√(n+1) in squared form. Here V can be
the volume, even if the sum lists only a subfamily of spectral values. -/
theorem moment_bound (A : List Nat) (V b n D : Nat) (hb : 0 < b) (hD : 0 < D)
    (hs : ExactScale A b n D)
    (resolvent : (n+1) * (scaledSum A b n D)^2 ≤ (D*V)^2) :
    (n+1) * (powerSum A n)^2 ≤ (V*b^n)^2 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hD)
  calc
    _ = (n+1) * (D * powerSum A n)^2 := by
      rw [Nat.mul_pow, Nat.mul_left_comm]
    _ ≤ (n+1) * (b^n * scaledSum A b n D)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sum_bound A b n D hb hs) 2)
    _ = (b^n)^2 * ((n+1) * (scaledSum A b n D)^2) := by
      rw [Nat.mul_pow, Nat.mul_left_comm]
    _ ≤ (b^n)^2 * (D*V)^2 := Nat.mul_le_mul_left _ resolvent
    _ = D^2 * (V*b^n)^2 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm (b^n), Nat.mul_assoc]

end R2D.Moment
