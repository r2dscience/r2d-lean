/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Raw weights in the complementary split comparison of Addendum 237.
Each of f and g reads only its own mark count. This is a hypothesis on
the domain of comparison. The functions need not initially agree.
Natural numbers represent whole counts or weights in a common unit.
-/
namespace R2D.Addendum237.Edits

/-- The directional total is the same on all splits of a given level. -/
def ByLevel (f g : Nat → Nat) : Prop :=
  ∀ b c p q, b + c = p + q → f b + g c = f p + g q

/-- A shared slope allows the two intercepts to differ. -/
def Affine (f g : Nat → Nat) (k : Nat) : Prop :=
  (∀ t, f t = f 0 + k * t) ∧ (∀ t, g t = g 0 + k * t)

/-- One mark can be assigned to either part at fixed total. -/
theorem adjacent {f g : Nat → Nat} (h : ByLevel f g) (b c : Nat) :
    f (b + 1) + g c = f b + g (c + 1) :=
  h _ _ _ _ (by omega)

/-- A negative common increment would exhaust a nonnegative count.
Use an arbitrary number of steps before taking a natural difference. -/
theorem first_growth {f g : Nat → Nat} (h : ByLevel f g) : f 0 ≤ f 1 := by
  have bound (t : Nat) : f 0 < f 1 + 1 ∨ g t + t ≤ g 0 := by
    induction t with
    | zero => exact .inr (by omega)
    | succ t ih =>
      have a := adjacent h 0 t
      simp only [Nat.zero_add] at a
      omega
  have a := bound (g 0 + 1)
  omega

theorem level_iff_affine (f g : Nat → Nat) :
    ByLevel f g ↔ ∃ k, Affine f g k := by
  constructor
  · intro h
    have grow := first_growth h
    have base := adjacent h 0 0
    simp only [Nat.zero_add] at base
    refine ⟨f 1 - f 0, ?_, ?_⟩
    · intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have a := adjacent h t 0
        simp only [Nat.zero_add] at a
        rw [Nat.mul_succ]
        omega
    · intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have a := adjacent h 0 t
        simp only [Nat.zero_add] at a
        rw [Nat.mul_succ]
        omega
  · rintro ⟨k, hf, hg⟩ b c p q sum
    have e := congrArg (fun n => k * n) sum
    simp only [Nat.mul_add] at e
    rw [hf b, hg c, hf p, hg q]
    omega

/-- On splits (0,1), (1,0), the weighted readings of (1,−2,1)
both vanish. Move the negative terms to the other side. -/
def Invisible (f g : Nat → Nat) : Prop :=
  g 1 = 2 * f 0 ∧ f 1 = 2 * g 0

def Extensions (f g : Nat → Nat) (α : Nat) : Prop :=
  ∀ t, f t = α * (t + 1) ∧ g t = α * (t + 1)

def Removals (f g : Nat → Nat) (β : Nat) : Prop :=
  ∀ t, f t = β * t ∧ g t = β * t

/-- The two-mark comparison forces both intercepts to equal the slope. -/
theorem extension_iff (f g : Nat → Nat) :
    ByLevel f g ∧ Invisible f g ↔ ∃ α, Extensions f g α := by
  constructor
  · rintro ⟨h, hg, hf⟩
    obtain ⟨k, u, v⟩ := (level_iff_affine f g).mp h
    have a := u 1
    have b := v 1
    rw [Nat.mul_one] at a b
    refine ⟨k, fun t => ?_⟩
    rw [u t, v t, Nat.mul_succ]
    omega
  · rintro ⟨α, w⟩
    constructor
    · apply (level_iff_affine f g).mpr
      refine ⟨α, fun t => ?_, fun t => ?_⟩
      · rw [(w t).1, (w 0).1, Nat.mul_succ α t, Nat.mul_one, Nat.add_comm]
      · rw [(w t).2, (w 0).2, Nat.mul_succ α t, Nat.mul_one, Nat.add_comm]
    · unfold Invisible
      rw [(w 1).2, (w 0).1, (w 1).1, (w 0).2]
      omega

theorem removal_iff (f g : Nat → Nat) :
    ByLevel f g ∧ f 0 = 0 ∧ g 0 = 0 ↔ ∃ β, Removals f g β := by
  constructor
  · rintro ⟨h, hf, hg⟩
    obtain ⟨k, u, v⟩ := (level_iff_affine f g).mp h
    exact ⟨k, fun t => ⟨by rw [u t, hf, Nat.zero_add], by rw [v t, hg, Nat.zero_add]⟩⟩
  · rintro ⟨β, w⟩
    have zeros : f 0 = 0 ∧ g 0 = 0 := by simpa using w 0
    refine ⟨(level_iff_affine f g).mpr ?_, zeros⟩
    exact ⟨β, fun t => by rw [zeros.1, Nat.zero_add, (w t).1],
              fun t => by rw [zeros.2, Nat.zero_add, (w t).2]⟩

/-- Positivity at the first possible edit suffices for positive
coefficients once both comparisons pass. -/
theorem positive_rules {u v d e : Nat → Nat}
    (up : ByLevel u v) (down : ByLevel d e) (origin : d 0 = 0 ∧ e 0 = 0)
    (test : Invisible u v) (pos : 0 < u 0 ∧ 0 < d 1) :
    ∃ α β, 0 < α ∧ 0 < β ∧ Extensions u v α ∧ Removals d e β := by
  obtain ⟨α, ext⟩ := (extension_iff u v).mp ⟨up, test⟩
  obtain ⟨β, rem⟩ := (removal_iff d e).mp ⟨down, origin⟩
  rw [(ext 0).1, (rem 1).1, Nat.mul_one, Nat.mul_one] at pos
  exact ⟨α, β, pos.1, pos.2, ext, rem⟩

theorem level_alone_insufficient :
    ByLevel (fun t => 2 + t) (fun t => 2 + t) ∧
    ¬Invisible (fun t => 2 + t) (fun t => 2 + t) := by
  constructor
  · intro b c p q h
    dsimp
    omega
  · unfold Invisible; decide

/-- Each split has two more primitive extensions than removals. -/
def plus (b c : Nat) := (b + 1) + (c + 1)
def minus (b c : Nat) := b + c
def level (b c : Nat) := b + c + 1

theorem weighted_totals {α β : Nat} {u v d e : Nat → Nat}
    (up : Extensions u v α) (down : Removals d e β) (b c : Nat) :
    u b + v c = α * (level b c + 1) ∧
    d b + e c = β * (level b c - 1) := by
  rw [(up b).1, (up c).2, (down b).1, (down c).2,
    ← Nat.mul_add, ← Nat.mul_add]
  unfold level
  exact ⟨congrArg (α * ·) (by omega), congrArg (β * ·) (by omega)⟩

theorem incidence_counts (b c : Nat) :
    0 < level b c ∧
    plus b c = level b c + 1 ∧ minus b c = level b c - 1 ∧
    plus b c + minus b c = 2 * level b c ∧
    plus b c - minus b c = 2 := by
  unfold level plus minus
  omega

/-- Cross multiplication of the directional excess fraction with 1/j.
The denominator stays positive even at the empty split. -/
theorem reciprocal_count (b c : Nat) :
    0 < plus b c + minus b c ∧
    (plus b c - minus b c) * level b c = plus b c + minus b c := by
  obtain ⟨hj, _, _, total, excess⟩ := incidence_counts b c
  rw [total, excess]
  omega

/-- Sum the actual degrees, one entry for each possible first count. -/
def degrees (s : Nat) :=
  (List.range (s + 1)).map (fun b => plus b (s - b) + minus b (s - b))

theorem square_incidence (s : Nat) :
    (degrees s).length = s + 1 ∧ (degrees s).sum = 2 * (s + 1)^2 := by
  have all (xs : List Nat) (h : ∀ b ∈ xs, b ≤ s) :
      (xs.map (fun b => plus b (s-b) + minus b (s-b))).sum =
        xs.length * (2 * (s+1)) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      specialize ih (fun b hb => h b (by simp [hb]))
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul xs.length]
      unfold plus minus
      omega
  unfold degrees
  refine ⟨by simp, ?_⟩
  rw [all _ (fun b hb => Nat.le_of_lt_succ (List.mem_range.mp hb)), List.length_range,
      Nat.mul_left_comm, Nat.pow_two]

/-- With z = α/β the unnormalized mass per split is 2j z^(j−1).
In a local common denominator write the two powers of z as
α^s β^(t+1) and α^(s+1) β^t. The common edge multiplicity is m.
This equality clears both incidence denominators. -/
theorem stationary_edge (α β s t m : Nat) :
    (2 * (s+1) * (α^s * β^(t+1))) * (m * α) * (2 * (s+2)) =
    (2 * (s+2) * (α^(s+1) * β^t)) * (m * β) * (2 * (s+1)) := by
  simp only [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The comparison row for α = a² and β = b², multiplied by 2j.
X and Y are the signed sums over extension and removal incidences,
respectively, and Z is the present value. -/
def rawRow (a b j X Y Z : Int) :=
  a*a*X + b*b*Y - (a*a*(j+1) + b*b*(j-1))*Z

theorem constant_zero (a b j z : Int) :
    rawRow a b j ((j+1)*z) ((j-1)*z) z = 0 := by
  simp only [rawRow, Int.add_mul, Int.mul_assoc, Int.sub_self]

/-- Signed diagonal conjugation without division. The same scale
D acts on every split of this level. The neighboring scales satisfy
Dp/D = a/b and Dm/D = b/a when the parameters are positive.
The remaining coefficient after adding the common shift is b²−a².
Dividing by 2jab gives g/j with g = (b²−a²)/(2ab). -/
theorem conjugate (a b j D Dp Dm X Y Z : Int)
    (up : b * Dp = a * D) (down : a * Dm = b * D) :
    D * rawRow a b j X Y Z + j * (a*a + b*b) * D * Z =
      a*b*(Dp*X + Dm*Y) + (b*b-a*a)*D*Z := by
  have out : a*b*(Dp*X) = D*(a*a*X) := by
    rw [← Int.mul_assoc, Int.mul_assoc a b Dp, up]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have inn : a*b*(Dm*Y) = D*(b*b*Y) := by
    rw [Int.mul_comm a b, ← Int.mul_assoc, Int.mul_assoc b a Dm, down]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [Int.mul_add (a*b), out, inn]
  simp only [rawRow, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Actual consecutive powers of a/b after a common denominator is
cleared. At the bottom the absent removal sum is zero. -/
theorem conjugate_powers (a b : Int) (s t : Nat) (X Y Z : Int) :
    (a^(s+1)*b^(t+1)) * rawRow a b (s+1) X Y Z +
      ((s:Int)+1) * (a*a + b*b) * (a^(s+1)*b^(t+1)) * Z =
    a*b*((a^(s+2)*b^t)*X + (a^s*b^(t+2))*Y) +
      (b*b-a*a)*(a^(s+1)*b^(t+1))*Z := by
  apply conjugate
  all_goals simp only [Int.pow_succ, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

theorem positive_excess (a b : Int) (ha : 0 < a) (h : a < b) : 0 < b*b-a*a := by
  have hb : 0 < b := by omega
  have e := Int.mul_lt_mul_of_pos_left h ha
  have f := Int.mul_lt_mul_of_pos_left h hb
  rw [Int.mul_comm a b] at e
  omega

end R2D.Addendum237.Edits
