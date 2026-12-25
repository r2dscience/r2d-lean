import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mixed reference and the reversal of a three-mark return

The nine comparisons are indexed by positions, even if some marks
coincide. The score may be any real-valued function on an additive
commutative group. The last part specializes to the integer lattice.
-/

namespace R2D206.Reversal

set_option autoImplicit false
noncomputable section

/-- Each cell sees all pairs of marks when the placements cycle independently.
The entries of M are meeting multiplicities. The entries of S can be signed. -/
theorem independent_cycles (M S : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, M i j * S (i + a) (j + b)) =
      (∑ i, ∑ j, M i j) * (∑ a, ∑ b, S a b) := by
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ a, ∑ b, S (i + a) b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Equiv.sum_comp (Equiv.addLeft j) (S (i + a))
    _ = _ := Equiv.sum_comp (Equiv.addLeft i) (fun a => ∑ b, S a b)

variable {G : Type*} [AddCommGroup G]

def turns (u v : G) : Fin 3 → G := ![u, v, -(u + v)]
def references (u v : G) : Fin 3 → G := ![u, v, u + v]

theorem balanced (u v : G) : (∑ i, turns u v i) = 0 := by
  rw [Fin.sum_univ_three]
  exact add_neg_cancel (u + v)

/-- Difference at one meeting, with the second argument held fixed. -/
def meeting (Q : G → ℝ) (x y : G) : ℝ := Q (y + x) - Q (y - x)

/-- Total signed difference of the nine meetings. -/
def D (Q : G → ℝ) (u v : G) : ℝ :=
  ∑ i, ∑ j, meeting Q (turns u v i) (references u v j)

def Passes (Q : G → ℝ) : Prop := ∀ u v, D Q u v = 0

def Parallelogram (Q : G → ℝ) : Prop :=
  ∀ u v, Q (u + v) + Q (u - v) = 2 * Q u + 2 * Q v

def doubled (Q : G → ℝ) (x : G) : ℝ := Q (x + x)

variable {Q : G → ℝ}

theorem meeting_neg (Q : G → ℝ) (x y : G) :
    meeting Q (-x) y = -meeting Q x y := by
  simp only [meeting, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem meeting_swap (he : ∀ x, Q (-x) = Q x) (x y : G) :
    meeting Q x y = meeting Q y x := by
  have e : Q (y - x) = Q (x - y) := by
    rw [← he (x - y), neg_sub]
  rw [meeting, meeting, add_comm y, e]

theorem meeting_self (h0 : Q 0 = 0) (x : G) :
    meeting Q x x = doubled Q x := by
  simp [meeting, doubled, h0]

/-- Exact cancellation, before any square-scaling assumption. -/
theorem nine_meetings (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x) (u v : G) :
    D Q u v = doubled Q u + doubled Q v - doubled Q (u + v) +
      2 * Q (u + v) - 2 * Q (u - v) := by
  simp only [D, Fin.sum_univ_three]
  change meeting Q u u + meeting Q u v + meeting Q u (u+v) +
      (meeting Q v u + meeting Q v v + meeting Q v (u+v)) +
      (meeting Q (-(u+v)) u + meeting Q (-(u+v)) v + meeting Q (-(u+v)) (u+v)) = _
  rw [meeting_neg, meeting_neg, meeting_neg, meeting_self h0, meeting_self h0,
    meeting_self h0, meeting_swap he (u+v) u, meeting_swap he (u+v) v,
    meeting_swap he u v]
  unfold meeting
  ring

theorem scaled_difference (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    (hs : ∀ x, Q (x+x) = 4 * Q x) (u v : G) :
    D Q u v = -2 * (Q (u+v) + Q (u-v) - 2 * Q u - 2 * Q v) := by
  rw [nine_meetings h0 he]
  simp only [doubled, hs]
  ring

/-- Two reference choices remove the terms on undoubled marks. -/
theorem opposite_sum (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x) (u v : G) :
    D Q u v + D Q u (-v) =
    2 * doubled Q u + 2 * doubled Q v - doubled Q (u+v) - doubled Q (u-v) := by
  have hv : doubled Q (-v) = doubled Q v := by
    simp only [doubled, ← neg_add, he]
  rw [nine_meetings h0 he, nine_meetings h0 he u (-v), hv, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem doubled_law (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    (hp : Passes Q) : Parallelogram (doubled Q) := by
  intro u v
  linarith only [opposite_sum h0 he u v, hp u v, hp u (-v)]

theorem halving_law (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    (hp : Passes Q) (hh : ∀ x : G, ∃ y, y+y=x) : Parallelogram Q := by
  intro x y
  obtain ⟨u, rfl⟩ := hh x
  obtain ⟨v, rfl⟩ := hh y
  have h := doubled_law h0 he hp u v
  simp only [doubled] at h
  rwa [show u+v+(u+v)=u+u+(v+v) by abel, show u-v+(u-v)=u+u-(v+v) by abel] at h

/-- The canonical quadratic part uses the same reference unit. -/
def core (Q : G → ℝ) (x : G) : ℝ := doubled Q x / 4

def remainder (Q : G → ℝ) (x : G) : ℝ := Q x - core Q x

/-- Constancy on every coset of the subgroup of doubled marks. -/
def ModDoubles (H : G → ℝ) : Prop := ∀ x y, H (x + (y + y)) = H x

theorem core_law (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    (hp : Passes Q) : Parallelogram (core Q) := by
  intro u v
  simp only [core]
  linarith only [doubled_law h0 he hp u v]

theorem core_at_zero (h0 : Q 0 = 0) : core Q 0 = 0 := by
  simp [core, doubled, h0]

theorem quadratic_scaling (h0 : Q 0 = 0) (h : Parallelogram Q)
    (x : G) : Q (x+x) = 4 * Q x := by
  have hx := h x x
  rw [sub_self, h0] at hx
  linarith only [hx]

theorem remainder_mod_doubles (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    (hp : Passes Q) : ModDoubles (remainder Q) := by
  intro x y
  let u := x + y
  have h := nine_meetings h0 he u y
  rw [hp] at h
  have hc := core_law h0 he hp u y
  have eq : remainder Q (u+y) = remainder Q (u-y) := by
    simp only [remainder, core] at hc ⊢
    linarith only [h,hc]
  rwa [show u+y = x+(y+y) by unfold u; abel,
    show u-y = x by unfold u; abel] at eq

theorem decomposition_iff (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x) :
    Passes Q ↔ ∃ P H : G → ℝ, P 0 = 0 ∧ Parallelogram P ∧ H 0 = 0 ∧
      ModDoubles H ∧ ∀ x, Q x = P x + H x := by
  constructor
  · intro hp
    exact ⟨core Q, remainder Q, core_at_zero h0, core_law h0 he hp,
      by simp [remainder, h0, core_at_zero h0],
      remainder_mod_doubles h0 he hp, fun x => by simp [remainder]⟩
  · rintro ⟨P,H,hP0,hP,hH0,hH,hQ⟩ u v
    have hd : ∀ x, H (x+x) = 0 := by
      intro x
      simpa only [zero_add,hH0] using hH 0 x
    have hplus : H (u+v) = H (u-v) := by
      rw [show u+v=u-v+(v+v) by abel, hH]
    rw [nine_meetings h0 he]
    simp only [doubled,hQ,hd,hplus,quadratic_scaling hP0 hP]
    linarith only [hP u v]

theorem unique_core {P H : G → ℝ} (hP0 : P 0 = 0) (hP : Parallelogram P)
    (hH0 : H 0 = 0) (hH : ModDoubles H) (hQ : ∀ x, Q x = P x + H x) :
    core Q = P ∧ remainder Q = H := by
  have eq : core Q = P := by
    funext x
    have hd : H (x+x) = 0 := by simpa only [zero_add,hH0] using hH 0 x
    rw [core, doubled, hQ, hd, quadratic_scaling hP0 hP]
    ring
  exact ⟨eq, by funext x; rw [remainder, eq, hQ]; ring⟩

/-- On the integer lattice a constant second difference determines every
entry, including those before the origin. -/
theorem second_difference (f : ℤ → ℝ) (a : ℝ)
    (h : ∀ n : ℤ, f (n+1) + f (n-1) = 2 * f n + 2*a) (n : ℤ) :
    f n = f 0 + (f 1 - f 0 - a) * (n:ℝ) + a * (n:ℝ)^2 := by
  have diff (i : ℤ) :
      f (i+1) - f i = f 1 - f 0 + 2*a*(i:ℝ) := by
    induction i using Int.induction_on with
    | hz => simp
    | hp k ih =>
      have step := h ((k:ℤ)+1)
      rw [add_sub_cancel_right] at step
      push_cast at *
      linarith only [step,ih]
    | hn k ih =>
      rw [sub_add_cancel]
      have step := h (-(k:ℤ))
      push_cast at *
      linarith only [step,ih]
  induction n using Int.induction_on with
  | hz => simp
  | hp k ih =>
    have step := diff k
    push_cast at *
    linarith only [step,ih]
  | hn k ih =>
    have step := diff (-(k:ℤ)-1)
    rw [sub_add_cancel] at step
    push_cast at *
    linarith only [step,ih]

abbrev Lattice := ℤ × ℤ

/-- Axis second differences suffice for a single quadratic form, even
without taking an arbitrary second argument in the parallelogram law. -/
theorem axis_formula {F : Lattice → ℝ} (h0 : F 0 = 0)
    (hx : ∀ p, F (p+(1,0)) + F (p-(1,0)) = 2*F p + 2*F (1,0))
    (hy : ∀ p, F (p+(0,1)) + F (p-(0,1)) = 2*F p + 2*F (0,1))
    (r s : ℤ) :
    F (r,s) = F (1,0) * (r:ℝ)^2 + (F (1,1) - F (1,0) - F (0,1)) * r * s +
      F (0,1) * (s:ℝ)^2 := by
  have hzero : F (0,0) = 0 := h0
  have alongX := second_difference (fun i => F (i,s)) (F (1,0))
    (fun i => by simpa using hx (i,s)) r
  have alongY (i : ℤ) := second_difference (fun j => F (i,j)) (F (0,1))
    (fun j => by simpa using hy (i,j)) s
  rw [alongX, alongY 0, alongY 1, hzero]
  ring

theorem quadratic_lattice {F : Lattice → ℝ} (h0 : F 0 = 0) (hF : Parallelogram F)
    (r s : ℤ) :
    F (r,s) = F (1,0) * (r:ℝ)^2 + (F (1,1) - F (1,0) - F (0,1)) * r * s +
      F (0,1) * (s:ℝ)^2 :=
  axis_formula h0 (fun p => hF p (1,0)) (fun p => hF p (0,1)) r s

theorem reduce_mod_two {H : Lattice → ℝ} (hH : ModDoubles H) (r s : ℤ) :
    H (r,s) = H (r%2, s%2) := by
  have eq : (r,s) = (r%2,s%2) + ((r/2,s/2) + (r/2,s/2)) := by
    rw [Prod.mk_add_mk, Prod.mk_add_mk]
    congr 1 <;> omega
  exact (congrArg H eq).trans (hH _ _)

/-- Every integer score which passes the mixed reversal is a polynomial
plus at most three independent residue values. -/
theorem lattice_normal_form {F : Lattice → ℝ} (h0 : F 0 = 0)
    (he : ∀ x, F (-x) = F x) (hp : Passes F) (r s : ℤ) :
    F (r,s) = core F (1,0) * (r:ℝ)^2 +
      (core F (1,1) - core F (1,0) - core F (0,1)) * r * s +
      core F (0,1) * (s:ℝ)^2 + remainder F (r%2,s%2) := by
  rw [← reduce_mod_two (remainder_mod_doubles h0 he hp) r s,
    ← quadratic_lattice (core_at_zero h0) (core_law h0 he hp) r s, remainder]
  ring

/-- Doubling only on three representatives removes the parity ambiguity. -/
theorem three_calibrations {F : Lattice → ℝ} (h0 : F 0 = 0)
    (he : ∀ x, F (-x) = F x) (hp : Passes F) :
    Parallelogram F ↔ F (2,0) = 4*F (1,0) ∧ F (0,2) = 4*F (0,1) ∧
      F (2,2) = 4*F (1,1) := by
  constructor
  · intro h
    exact ⟨quadratic_scaling h0 h (1,0), quadratic_scaling h0 h (0,1),
      quadratic_scaling h0 h (1,1)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have hz : remainder F (0,0) = 0 := by
      change remainder F 0 = 0
      rw [remainder, h0, core_at_zero h0, sub_self]
    have ha : remainder F (1,0) = 0 := by
      change F (1,0) - F (2,0) / 4 = 0
      linarith only [h₁]
    have hb : remainder F (0,1) = 0 := by
      change F (0,1) - F (0,2) / 4 = 0
      linarith only [h₂]
    have hc : remainder F (1,1) = 0 := by
      change F (1,1) - F (2,2) / 4 = 0
      linarith only [h₃]
    have eq : F = core F := by
      funext p
      obtain ⟨r,s⟩ := p
      apply sub_eq_zero.mp
      change remainder F (r,s) = 0
      rw [reduce_mod_two (remainder_mod_doubles h0 he hp)]
      rcases Int.emod_two_eq_zero_or_one r with hr|hr <;>
        rcases Int.emod_two_eq_zero_or_one s with hs|hs <;>
        rw [hr,hs] <;> assumption
    exact eq.symm ▸ core_law h0 he hp

/-- Reversing the second argument is equivalent to reversing the first. -/
theorem flip_argument (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x) (u v : G) :
    D Q u (-v) = D Q (-u) v := by
  have hd (x : G) : doubled Q (-x) = doubled Q x := by
    simp only [doubled, ← neg_add, he]
  rw [nine_meetings h0 he, nine_meetings h0 he (-u), hd, hd,
    show -u+v = -(u + -v) by abel, hd, he, show -u-v = -(u - -v) by abel, he]

/-- Restricting one argument gives a local quadratic identity for the core
and one period for the remainder. -/
theorem one_direction (h0 : Q 0 = 0) (he : ∀ x, Q (-x) = Q x)
    {v : G} (hv : ∀ u, D Q u v = 0) :
    (∀ u, core Q (u+v) + core Q (u-v) = 2 * core Q u + 2 * core Q v) ∧
    (∀ x, remainder Q (x+(v+v)) = remainder Q x) := by
  have law (u : G) : core Q (u+v) + core Q (u-v) = 2 * core Q u + 2 * core Q v := by
    have h := opposite_sum h0 he u v
    rw [flip_argument h0 he, hv, hv] at h
    unfold core
    linarith only [h]
  refine ⟨law, ?_⟩
  intro x
  have h := nine_meetings h0 he (x+v) v
  rw [hv, add_sub_cancel_right, add_assoc x v v] at h
  have l := law (x+v)
  rw [add_sub_cancel_right, add_assoc x v v] at l
  simp only [remainder, core] at l ⊢
  linarith only [h,l]

theorem iterate_period (f : ℤ → ℝ) (hf : ∀ k, f (k+1) = f k)
    (n : ℤ) : f n = f 0 := by
  induction n using Int.induction_on with
  | hz => rfl
  | hp k ih => exact (hf k).trans ih
  | hn k ih =>
    have s := hf (-(k:ℤ)-1)
    rw [sub_add_cancel] at s
    exact s.symm.trans ih

theorem two_periods {H : Lattice → ℝ}
    (hx : ∀ x, H (x+((1,0)+(1,0))) = H x)
    (hy : ∀ x, H (x+((0,1)+(0,1))) = H x) : ModDoubles H := by
  rintro ⟨r,s⟩ ⟨a,b⟩
  have h₁ : H (r + (a+a), s) = H (r,s) := by
    have g := iterate_period (fun k => H (r + (k+k), s)) (by
      intro k
      dsimp only
      rw [show (r+(k+1+(k+1)),s) = (r+(k+k),s) + ((1,0)+(1,0)) by
        rw [Prod.mk_add_mk,Prod.mk_add_mk]
        congr 1 <;> omega]
      exact hx _) a
    simpa using g
  have h₂ := iterate_period (fun k => H (r + (a+a),s + (k+k))) (by
    intro k
    dsimp only
    rw [show (r+(a+a),s+(k+1+(k+1))) = (r+(a+a),s+(k+k)) + ((0,1)+(0,1)) by
      rw [Prod.mk_add_mk,Prod.mk_add_mk]
      congr 1 <;> omega]
    exact hy _) b
  rw [Prod.mk_add_mk, Prod.mk_add_mk]
  simpa only [add_zero,h₁] using h₂

/-- Testing the second mark at only the two coordinate units already
characterizes the full mixed reversal test on the integer lattice. -/
theorem unit_tests_iff {F : Lattice → ℝ} (h0 : F 0 = 0) (he : ∀ x, F (-x) = F x) :
    Passes F ↔ (∀ u, D F u (1,0) = 0) ∧ (∀ u, D F u (0,1) = 0) := by
  constructor
  · intro h
    exact ⟨fun u => h u _, fun u => h u _⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨lx,px⟩ := one_direction h0 he hx
    obtain ⟨ly,py⟩ := one_direction h0 he hy
    have expr := axis_formula (core_at_zero h0) lx ly
    have law : Parallelogram (core F) := by
      rintro ⟨r,s⟩ ⟨a,b⟩
      rw [Prod.mk_add_mk, Prod.mk_sub_mk]
      rw [expr (r+a) (s+b), expr (r-a) (s-b), expr r s, expr a b]
      push_cast
      ring
    apply (decomposition_iff h0 he).mpr
    exact ⟨core F, remainder F, core_at_zero h0, law,
      by rw [remainder,core_at_zero h0,h0,sub_self],
      two_periods px py, fun x => by simp [remainder]⟩

end
end R2D206.Reversal
