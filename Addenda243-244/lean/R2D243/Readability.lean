/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Addendum 241. Gravitational Area and the Unreadability of Its Recurrence.

A history is an element of H. Its entire surviving observation belongs to Q.
An exact directed recurrence is compared by cross multiplication. No numerical
calibration, physical law, or choice of observation is built into this test.
-/

namespace R2D.A241

/-- N counts enclosing occurrences and L counts local closures on one
comparison domain. N may vanish. The denominator must be positive. -/
structure Tally where
  N : Nat
  L : Nat
  local_pos : 0 < L

/-- Equality of directed recurrence ratios, without rounding or division. -/
def SameRate (x y : Tally) : Prop := x.N * y.L = y.N * x.L

theorem rate_trans {x y z : Tally} (xy : SameRate x y) (yz : SameRate y z) :
    SameRate x z := by
  unfold SameRate at *
  apply Nat.eq_of_mul_eq_mul_right y.local_pos
  calc
    x.N * z.L * y.L = x.N * y.L * z.L := by ac_rfl
    _ = y.N * x.L * z.L := by rw [xy]
    _ = y.N * z.L * x.L := by ac_rfl
    _ = z.N * y.L * x.L := by rw [yz]
    _ = z.N * x.L * y.L := by ac_rfl

theorem same_local_iff {x y : Tally} (e : x.L = y.L) :
    SameRate x y ↔ x.N = y.N := by
  unfold SameRate
  rw [e, Nat.mul_right_cancel_iff y.local_pos]

section Record
variable {H Q A : Type}

/-- The full record distinguishes every required difference in f. -/
def Retains (q : H → Q) (f : H → A) : Prop := ∀ h k, q h = q k → f h = f k

/-- A witness of unreadability must agree on the entire record. -/
def Hidden (q : H → Q) (c : H → Tally) : Prop :=
  ∃ h k, q h = q k ∧ ¬ SameRate (c h) (c k)

/-- The decoder need only give a representative of the correct ratio.
Its domain consists of attained records, even for H empty. -/
def ReadsRate (q : H → Q) (c : H → Tally) : Prop :=
  ∃ f : {r : Q // ∃ h, q h = r} → Tally,
    ∀ h, SameRate (f ⟨q h, h, rfl⟩) (c h)

theorem rate_decoder_iff (q : H → Q) (c : H → Tally) :
    ReadsRate q c ↔ ¬ Hidden q c := by
  constructor
  · rintro ⟨f,hf⟩ ⟨h,k,e,diff⟩
    have eq : (⟨q h,h,rfl⟩ : {r : Q // ∃ j, q j = r}) = ⟨q k,k,rfl⟩ :=
      Subtype.ext e
    have eh := hf h
    rw [eq] at eh
    exact diff (rate_trans (show SameRate (c h) _ from Eq.symm eh) (hf k))
  · intro free
    refine ⟨fun r => c (Classical.choose r.property), ?_⟩
    intro h
    let r : {s : Q // ∃ j, q j = s} := ⟨q h,h,rfl⟩
    apply Classical.byContradiction
    intro bad
    exact free ⟨Classical.choose r.property, h, Classical.choose_spec r.property, bad⟩

theorem hidden_iff_no_decoder (q : H → Q) (c : H → Tally) :
    Hidden q c ↔ ¬ ReadsRate q c := by
  rw [rate_decoder_iff]
  exact Classical.not_not.symm

theorem hidden_iff_unequal {q : H → Q} {c : H → Tally}
    (localRead : Retains q (fun h => (c h).L)) :
    Hidden q c ↔ ∃ h k, q h = q k ∧ (c h).N ≠ (c k).N := by
  constructor
  · rintro ⟨h,k,e,diff⟩
    exact ⟨h,k,e,fun same => diff ((same_local_iff (localRead h k e)).mpr same)⟩
  · rintro ⟨h,k,e,diff⟩
    exact ⟨h,k,e,fun same => diff ((same_local_iff (localRead h k e)).mp same)⟩

theorem hidden_forces_unequal {q : H → Q} {c : H → Tally}
    (hidden : Hidden q c) (localRead : Retains q (fun h => (c h).L)) :
    ∃ h k, q h = q k ∧ (c h).N ≠ (c k).N :=
  (hidden_iff_unequal localRead).mp hidden

/-- An injective tally reading suffices even when it is recovered indirectly. -/
theorem injective_counter {q : H → Q} {c : H → Tally} {f : Nat → A}
    (localRead : Retains q (fun h => (c h).L))
    (mark : Retains q (fun h => f (c h).N))
    (separates : ∀ i j, f i = f j → i = j) : ReadsRate q c := by
  apply (rate_decoder_iff q c).mpr
  intro hidden
  obtain ⟨h,k,e,diff⟩ := hidden_forces_unequal hidden localRead
  exact diff (separates _ _ (mark h k e))

end Record

section Deterministic
variable {H Q A : Type}

/-- The response after n steps of a specified deterministic update.
The function can depend arbitrarily on the current reading. -/
def walk (F : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => F (walk F x n)

theorem walk_concat (F : A → A) (x : A) (a b : Nat) :
    walk F x (a+b) = walk F (walk F x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg F ih

/-- A deterministic response revisiting one value repeats from then on.
This concerns the mathematical update. Actual passages need only be admitted
for the chosen prefixes. -/
theorem repeated_tail {F : A → A} {x : A} {a b : Nat}
    (e : walk F x a = walk F x b) (s : Nat) :
    walk F x (a+s) = walk F x (b+s) := by
  rw [walk_concat, walk_concat F x b, e]

/-- If the origin and endpoint are readable on each record and L is retained,
unequal rates force a repeated response along at least one such trajectory. -/
theorem hidden_forces_repeat {q : H → Q} {c : H → Tally}
    (F : A → A) (start : H → A) (hidden : Hidden q c)
    (localRead : Retains q (fun h => (c h).L))
    (origin : Retains q start)
    (endpoint : Retains q (fun h => walk F (start h) (c h).N)) :
    ∃ h k, q h = q k ∧ (c h).N ≠ (c k).N ∧
      ∀ s, walk F (start h) ((c h).N + s) = walk F (start h) ((c k).N + s) := by
  obtain ⟨h,k,e,diff⟩ := hidden_forces_unequal hidden localRead
  have eq : walk F (start h) (c h).N = walk F (start k) (c k).N := endpoint h k e
  rw [← origin h k e] at eq
  exact ⟨h,k,e,diff,repeated_tail eq⟩

/-- P may be either strict direction on any scale, or any strict relation. -/
theorem walk_strict (P : A → A → Prop)
    (chain : ∀ a b d, P a b → P b d → P a d)
    {F : A → A} (step : ∀ y, P y (F y))
    (x : A) {a b : Nat} (lt : a < b) : P (walk F x a) (walk F x b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases eq : a = b
    · subst a
      exact step (walk F x b)
    · exact chain _ _ _ (ih (by omega)) (step (walk F x b))

theorem strict_counter {q : H → Q} {c : H → Tally}
    (F : A → A) (start : H → A) (P : A → A → Prop)
    (irreflexive : ∀ a, ¬ P a a) (chain : ∀ a b d, P a b → P b d → P a d)
    (step : ∀ y, P y (F y))
    (localRead : Retains q (fun h => (c h).L))
    (origin : Retains q start)
    (endpoint : Retains q (fun h => walk F (start h) (c h).N)) :
    ReadsRate q c := by
  apply (rate_decoder_iff q c).mpr
  intro hidden
  obtain ⟨h,k,_,diff,tail⟩ := hidden_forces_repeat F start hidden localRead origin endpoint
  have eq := tail 0
  simp only [Nat.add_zero] at eq
  rcases Nat.lt_or_gt_of_ne diff with smaller | larger
  · have p := walk_strict P chain step (start h) smaller
    rw [eq] at p
    exact irreflexive _ p
  · have p := walk_strict P chain step (start h) larger
    rw [eq] at p
    exact irreflexive _ p

/-- The last step may terminate the process. Comparison inside a prefix
requires no condition on later outputs of F. -/
theorem walk_strict_prefix (P : A → A → Prop)
    (chain : ∀ a b d, P a b → P b d → P a d)
    {F : A → A} (x : A) {a b : Nat} (lt : a < b)
    (step : ∀ j, j < b → P (walk F x j) (walk F x (j+1))) :
    P (walk F x a) (walk F x b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a = b
    · subst a
      exact step b (Nat.lt_succ_self b)
    · exact chain _ _ _ (ih (by omega) (fun j hj => step j (by omega)))
        (step b (Nat.lt_succ_self b))

/-- A strict update need only progress up to the last cut of each actual
history. The reference can differ between distinguishable records. -/
theorem strict_prefix_counter {q : H → Q} {c : H → Tally}
    (F : A → A) (start : H → A) (P : A → A → Prop)
    (irreflexive : ∀ a, ¬ P a a) (chain : ∀ a b d, P a b → P b d → P a d)
    (step : ∀ h j, j < (c h).N → P (walk F (start h) j) (walk F (start h) (j+1)))
    (localRead : Retains q (fun h => (c h).L))
    (origin : Retains q start)
    (endpoint : Retains q (fun h => walk F (start h) (c h).N)) :
    ReadsRate q c := by
  apply (rate_decoder_iff q c).mpr
  intro hidden
  obtain ⟨h,k,e,diff⟩ := hidden_forces_unequal hidden localRead
  have eq : walk F (start h) (c h).N = walk F (start k) (c k).N := endpoint h k e
  rcases Nat.lt_or_gt_of_ne diff with smaller | larger
  · have p := walk_strict_prefix P chain (start k) smaller (step k)
    rw [origin h k e] at eq
    rw [eq] at p
    exact irreflexive _ p
  · have p := walk_strict_prefix P chain (start h) larger (step h)
    rw [← origin h k e] at eq
    rw [eq] at p
    exact irreflexive _ p

end Deterministic

section Resolution
variable {H Q : Type}

/-- Jointly calibrated additive readings in signed integer ticks.
A bound on equal reported values is a bound on the true change between
endpoints. It must include the uncertainty in the initial reference. -/
def Within (q : H → Q) (gain : H → Int) (width : Nat) : Prop :=
  ∀ h k, q h = q k → (gain h - gain k).natAbs ≤ width

/-- Tick size d may be positive or negative. -/
def TickLaw (c : H → Tally) (gain : H → Int) (d : Int) : Prop :=
  ∀ h, gain h = (c h).N * d

theorem exact_tick_counter {q : H → Q} {c : H → Tally} {gain : H → Int} {d : Int}
    (localRead : Retains q (fun h => (c h).L))
    (measured : Retains q gain) (rule : TickLaw c gain d) (nz : d ≠ 0) :
    ReadsRate q c := by
  apply injective_counter (f := fun n => (n : Int) * d) localRead
  · intro h k e
    exact (rule h).symm.trans ((measured h k e).trans (rule k))
  · intro i j e
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right nz e)

theorem width_bound {q : H → Q} {c : H → Tally}
    {gain : H → Int} {width : Nat} {d : Int}
    (measured : Within q gain width) (rule : TickLaw c gain d)
    {h k : H} (eq : q h = q k) :
    ((↑(c h).N : Int) - (c k).N).natAbs * d.natAbs ≤ width := by
  have b := measured h k eq
  rw [rule h, rule k, ← Int.sub_mul, Int.natAbs_mul] at b
  exact b

theorem ambiguity_bound {q : H → Q} {c : H → Tally}
    {gain : H → Int} {width : Nat} {d : Int}
    (measured : Within q gain width) (rule : TickLaw c gain d)
    (nz : d ≠ 0) {h k : H} (eq : q h = q k) :
    ((↑(c h).N : Int) - (c k).N).natAbs ≤ width / d.natAbs :=
  (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nz))).mpr
    (width_bound measured rule eq)

theorem hidden_requires_width {q : H → Q} {c : H → Tally}
    {gain : H → Int} {width : Nat} {d : Int}
    (hidden : Hidden q c) (localRead : Retains q (fun h => (c h).L))
    (measured : Within q gain width) (rule : TickLaw c gain d) :
    d.natAbs ≤ width := by
  obtain ⟨h,k,e,diff⟩ := hidden_forces_unequal hidden localRead
  have nz : (↑(c h).N : Int) - (c k).N ≠ 0 := by omega
  have pos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nz)
  exact Nat.le_trans (Nat.le_mul_of_pos_left d.natAbs pos) (width_bound measured rule e)

theorem resolved_tick_counter {q : H → Q} {c : H → Tally}
    {gain : H → Int} {width : Nat} {d : Int}
    (localRead : Retains q (fun h => (c h).L))
    (measured : Within q gain width) (rule : TickLaw c gain d)
    (small : width < d.natAbs) : ReadsRate q c :=
  (rate_decoder_iff q c).mpr (fun hidden =>
    (Nat.not_le.mpr small) (hidden_requires_width hidden localRead measured rule))

/-- The width criterion is sharp. One report for histories with one and two
occurrences and the same L achieves equality. This is a possibility claim,
not a claim that every wide instrument loses the distinction. -/
theorem sharp_width (d : Int) (width : Nat) (wide : d.natAbs ≤ width) :
    ∃ (q : Bool → Unit) (c : Bool → Tally) (gain : Bool → Int),
      Retains q (fun h => (c h).L) ∧ TickLaw c gain d ∧
      Within q gain width ∧ Hidden q c := by
  let c : Bool → Tally := fun h => ⟨if h then 2 else 1, 4, by decide⟩
  refine ⟨fun _ => (), c, fun h => (c h).N * d, fun _ _ _ => rfl,
    fun _ => rfl, ?_, false, true, rfl, ?_⟩
  · intro h k _
    rw [← Int.sub_mul, Int.natAbs_mul]
    cases h <;> cases k <;> simp [c] <;> omega
  · unfold SameRate
    decide

/-- Knowing the exact rise and the numerator can leave the ratio hidden.
Only the positive local tally changes here. -/
theorem denominator_needed (d : Int) :
    ∃ (q : Bool → Unit) (c : Bool → Tally) (gain : Bool → Int),
      Retains q (fun h => (c h).N) ∧ Retains q gain ∧ TickLaw c gain d ∧
      Hidden q c := by
  let c : Bool → Tally := fun h =>
    ⟨1, if h then 4 else 2, by split <;> decide⟩
  refine ⟨fun _ => (), c, fun _ => d, fun _ _ _ => rfl, fun _ _ _ => rfl,
    ?_, false, true, rfl, ?_⟩
  · intro h
    simp [c]
  · unfold SameRate
    decide

/-- A common endpoint is insufficient without a reference. Two different
starting levels lead to the same final level under the same tick law. -/
theorem origin_needed (d : Int) :
    ∃ (q : Bool → Unit) (c : Bool → Tally) (start finish : Bool → Int),
      Retains q (fun h => (c h).L) ∧ Retains q finish ∧
      TickLaw c (fun h => finish h - start h) d ∧ Hidden q c := by
  let c : Bool → Tally := fun h => ⟨if h then 2 else 1, 4, by decide⟩
  refine ⟨fun _ => (), c, fun h => -((c h).N * d), fun _ => 0,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, false, true, rfl, ?_⟩
  · intro h
    simp
  · unfold SameRate
    decide

end Resolution

end R2D.A241
