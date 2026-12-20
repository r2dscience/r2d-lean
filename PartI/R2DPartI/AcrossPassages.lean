import R2DPartI.SharedEnclosure
import R2DPartI.Readings

/-!
# Slot consistency across the common family of divisions

This is the general form of the worked BlockOccupancy theorem. An
edge means two words occur in one admissible division. The catalogue
lists block positions with multiplicity, not just the distinct words.
Each division contains one of every mark, so the catalogue has a
common positive number of positions per mark. Native word multiplicity
is independently required to be common and positive. With one actual
word per mark per division, Δτ = 0. This tests P2 with ΔR = 0.
-/

set_option autoImplicit false
namespace R2D.PartI.AcrossPassages
open SharedEnclosure Realization

variable {X M : Type} {near : X → X → Prop} {label : X → M}
    (c : Certificate near label)

include c in
/-- A quantity preserved on edges must agree throughout the family.
The lower-rank witnesses of the label certificate connect every word
to a singleton, and all distinct singletons are adjacent. -/
theorem constant [Nontrivial M] {Z : Type} (r : X → Z)
    (edge : ∀ x y, near x y → r x = r y) (x : X) (m : M) : r x = r (c.root m) := by
  suffices h : ∀ n, ∀ y, c.rank y = n → r y = r (c.root m) from h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    by_cases zero : c.rank y = 0
    · refine (congrArg r (c.initial y zero)).trans ?_
      by_cases e : label y = m
      · rw [e]
      exact edge _ _ (c.clique _ _ e)
    obtain ⟨k,hk⟩ := exists_ne (label y)
    obtain ⟨z,hz,_,lt⟩ := c.rule y (Nat.pos_of_ne_zero zero) k hk.symm
    exact (edge _ _ hz).trans (ih _ (lt.trans_eq hy) z rfl)

variable [DecidableEq M] (xs : List X) (s : X → ℕ) (t : ℕ)

def fiber (g : X → M) (m : M) := xs.filter (fun x => g x == m)
def mass (g : X → M) (m : M) := ((fiber xs g m).map s).sum

def Consistent (g : X → M) : Prop := ∀ x y, g x = g y → s x = s y

def Fits (rel : X → X → Prop) (g : X → M) : Prop :=
  ∀ x y, rel x y →
    BiasedOccupancy (Real.log ((s y : ℝ) / s x)) 0
      (asymmetry (Readings.deltaP (Readings.K t (mass xs s g (g x)))
        (Readings.K t (mass xs s g (g y)))) 0)

variable {xs s t} {n : ℕ} (cover : ∀ m, (fiber xs label m).length = n)
    (pos : ∀ x, 0 < s x) (hn : 0 < n) (ht : 0 < t)

include cover pos hn in
theorem mass_pos (m : M) : 0 < mass xs s label m := by
  have len := cover m
  unfold mass
  generalize fiber xs label m = ys at *
  cases ys with
  | nil => simp at len; omega
  | cons w ws => exact Nat.add_pos_left (pos w) _

include cover pos hn ht in
theorem fits_iff :
    Fits xs s t near label ↔ ∀ x y, near x y →
      (s x : ℝ) / mass xs s label (label x) = (s y : ℝ) / mass xs s label (label y) := by
  unfold Fits
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => ?_
  have sx : (0 : ℝ) < s x := Nat.cast_pos.mpr (pos x)
  have sy : (0 : ℝ) < s y := Nat.cast_pos.mpr (pos y)
  have tx : (0 : ℝ) < mass xs s label (label x) := Nat.cast_pos.mpr (mass_pos cover pos hn _)
  have ty : (0 : ℝ) < mass xs s label (label y) := Nat.cast_pos.mpr (mass_pos cover pos hn _)
  have t0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have same := Readings.directional_identity t0 t0 tx ty
  rw [sub_self, zero_add] at same
  rw [BiasedOccupancy, asymmetry, sub_zero, zero_add, same,
    Real.log_injOn_pos.eq_iff (div_pos sy sx) (div_pos ty tx),
    div_eq_div_iff sx.ne' tx.ne', div_eq_div_iff tx.ne' ty.ne', mul_comm
      (mass xs s label (label y) : ℝ), eq_comm]

include cover in
theorem mass_constant (same : Consistent s label) (x : X) :
    mass xs s label (label x) = n * s x := by
  let ys := fiber xs label (label x)
  have eq : ys.map s = ys.map (fun _ => s x) := by
    apply List.map_congr_left
    intro y hy
    exact same y x (beq_iff_eq.mp (List.mem_filter.mp hy).2)
  change (ys.map s).sum = _
  rw [eq, List.map_const', List.sum_replicate, show ys.length = n from cover _]
  simp

include c cover pos hn ht in
/-- A connected family ties all the comparisons together. Fitting the
same additive slot rule in the possible and realized readings works
exactly when equivalent words contribute the same number of slots. -/
theorem iff_consistent [Nontrivial M] :
    Fits xs s t near label ↔ Consistent s label := by
  rw [fits_iff cover pos hn ht]
  constructor
  · intro h x y e
    let r (z : X) : ℝ := (s z : ℝ) / mass xs s label (label z)
    have q := (constant c r h x (label y)).trans (constant c r h y (label y)).symm
    dsimp [r] at q
    rw [e] at q
    have p : (0 : ℝ) < mass xs s label (label y) := Nat.cast_pos.mpr (mass_pos cover pos hn _)
    exact_mod_cast (div_left_inj' p.ne').mp q
  · intro h x y _
    rw [mass_constant cover h x, mass_constant cover h y, Nat.cast_mul, Nat.cast_mul]
    have sx : (0 : ℝ) < s x := Nat.cast_pos.mpr (pos x)
    have sy : (0 : ℝ) < s y := Nat.cast_pos.mpr (pos y)
    rw [div_eq_div_iff (mul_pos (Nat.cast_pos.mpr hn) sx).ne'
      (mul_pos (Nat.cast_pos.mpr hn) sy).ne']
    ring

end R2D.PartI.AcrossPassages
