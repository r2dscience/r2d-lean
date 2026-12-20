import R2DPartI.Adjacent

/-!
# A finite realization model for Part I, Postulate 2

X indexes the possible realizations of ONE local class. They are witnesses
inside a fixed comparison, with no trajectory through successive boundaries.
For each witness, the enclosure supplies a family of compatible extensions
and a subfamily left by a separately specified productive restriction.
Natural numbers record the sizes of the families, including repetitions.

The structural reading below uses all pairs of a realized occurrence and
an admitted extension of the same witness, once each. Identifying actual
occupied slots with those pairs and calibrating retention from the
restriction are premises. Neither is a consequence of recursive carry.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.Occupied
open Realization

structure ClassData (X : Type) where
  reps : X → ℕ
  possible : X → ℕ
  admitted : X → ℕ
  restricts : ∀ x, admitted x ≤ possible x

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (i : ClassData X) (k : ClassData Y)

/-- A construction of compatible slots. Finite ordinals give indices
within each counted family. -/
abbrev Pairs := (x : X) × Fin (i.reps x) × Fin (i.admitted x)

def nu : ℕ := ∑ x, i.reps x
def theta : ℕ := ∑ x, i.possible x
def kept : ℕ := ∑ x, i.admitted x
def joint : ℕ := ∑ x, i.reps x * i.admitted x

/-- An independently specified bijection lets us count the slots. -/
theorem count {S : Type} [Fintype S] (e : S ≃ Pairs i) :
    Fintype.card S = joint i := by
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, joint]

theorem kept_le : kept i ≤ theta i :=
  Finset.sum_le_sum (fun x _ => i.restricts x)

def K : ℝ := Readings.K (Fintype.card X) (theta i)
def q : ℝ := (kept i : ℝ) / theta i

/-- The occurrence-weighted extension mean divided by the native mean,
both measured after the productive restriction. -/
def gamma : ℝ :=
  ((joint i : ℝ) / nu i) / ((kept i : ℝ) / Fintype.card X)

structure Positive : Prop where
  native : 0 < Fintype.card X
  occurrences : 0 < nu i
  extensions : 0 < theta i
  remaining : 0 < kept i
  slots : 0 < joint i

theorem gamma_pos (h : Positive i) : 0 < gamma i :=
  div_pos (div_pos (Nat.cast_pos.mpr h.slots) (Nat.cast_pos.mpr h.occurrences))
    (div_pos (Nat.cast_pos.mpr h.remaining) (Nat.cast_pos.mpr h.native))

theorem q_pos (h : Positive i) : 0 < q i :=
  div_pos (Nat.cast_pos.mpr h.remaining) (Nat.cast_pos.mpr h.extensions)

theorem K_pos (h : Positive i) : 0 < K i :=
  div_pos (Nat.cast_pos.mpr h.extensions) (Nat.cast_pos.mpr h.native)

/-- The exact single-class count decomposition. -/
theorem decomposition (h : Positive i) :
    (joint i : ℝ) = (nu i : ℝ) * K i * q i * gamma i := by
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr h.native
  have hv : (0 : ℝ) < nu i := Nat.cast_pos.mpr h.occurrences
  have ht : (0 : ℝ) < theta i := Nat.cast_pos.mpr h.extensions
  have ha : (0 : ℝ) < kept i := Nat.cast_pos.mpr h.remaining
  unfold K Readings.K q gamma
  field_simp
  ring

private theorem slot_log {S : Type} [Fintype S] (e : S ≃ Pairs i)
    (h : Positive i) :
    Real.log (Fintype.card S) = Real.log (nu i) + Real.log (K i) +
      Real.log (q i) + Real.log (gamma i) := by
  have hv : (0 : ℝ) < nu i := Nat.cast_pos.mpr h.occurrences
  have hk := K_pos i h
  have ha := q_pos i h
  rw [count i e, decomposition i h,
    Real.log_mul (mul_pos (mul_pos hv hk) ha).ne' (gamma_pos i h).ne',
    Real.log_mul (mul_pos hv hk).ne' ha.ne', Real.log_mul hv.ne' hk.ne']

variable {S T : Type} [Fintype S] [Fintype T]
    (ei : S ≃ Pairs i) (ek : T ≃ Pairs k)
    (hi : Positive i) (hk : Positive k) {dR : ℝ}
    (calibration : dR = Real.log (q i) - Real.log (q k))

include ei ek hi hk calibration in
/-- The only remaining error in P2, once the slot interpretation and
independent retention calibration have been justified. No P1 premise. -/
theorem residual :
    Real.log ((Fintype.card T : ℝ) / Fintype.card S) -
      (Real.log ((nu k : ℝ) / nu i) + asymmetry (Readings.deltaP (K i) (K k)) dR)
      = Real.log (gamma k) - Real.log (gamma i) := by
  have hs : (0 : ℝ) < Fintype.card S :=
    Nat.cast_pos.mpr ((count i ei).symm ▸ hi.slots)
  have ht : (0 : ℝ) < Fintype.card T :=
    Nat.cast_pos.mpr ((count k ek).symm ▸ hk.slots)
  rw [Real.log_div ht.ne' hs.ne', slot_log i ei hi, slot_log k ek hk,
    Real.log_div (Nat.cast_pos.mpr hk.occurrences).ne' (Nat.cast_pos.mpr hi.occurrences).ne',
    asymmetry, Readings.deltaP, calibration]
  ring

include ei ek hi hk calibration in
theorem p2_iff :
    BiasedOccupancy (Real.log ((Fintype.card T : ℝ) / Fintype.card S))
      (Real.log ((nu k : ℝ) / nu i)) (asymmetry (Readings.deltaP (K i) (K k)) dR)
    ↔ gamma k = gamma i := by
  unfold BiasedOccupancy
  rw [← sub_eq_zero, residual i k ei ek hi hk calibration, sub_eq_zero]
  exact ⟨fun h => Real.log_injOn_pos (gamma_pos k hk) (gamma_pos i hi) h, congrArg Real.log⟩

/-- A count-level decorrelation condition. -/
def Balanced : Prop :=
  joint i * Fintype.card X = nu i * kept i

include hi in
theorem gamma_one_iff : gamma i = 1 ↔ Balanced i := by
  have hv : (0 : ℝ) < nu i := Nat.cast_pos.mpr hi.occurrences
  have ha : (0 : ℝ) < kept i := Nat.cast_pos.mpr hi.remaining
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hi.native
  unfold gamma Balanced
  rw [div_eq_iff (div_pos ha hn).ne', one_mul, div_eq_div_iff hv.ne' hn.ne', mul_comm (kept i : ℝ)]
  norm_cast

/-- All witnesses can be repeated unequally if the admitted extension
count does not depend on the witness within this class. -/
theorem balanced_extensions {a : ℕ} (flat : ∀ x, i.admitted x = a) :
    Balanced i := by
  simp [Balanced, joint, kept, nu, flat, ← Finset.sum_mul]
  ring

theorem balanced_repetitions {r : ℕ} (flat : ∀ x, i.reps x = r) :
    Balanced i := by
  simp [Balanced, joint, kept, nu, flat, ← Finset.mul_sum]
  ring

include ei ek hi hk calibration in
theorem p2_of_balance (bi : Balanced i) (bk : Balanced k) :
    BiasedOccupancy (Real.log ((Fintype.card T : ℝ) / Fintype.card S))
      (Real.log ((nu k : ℝ) / nu i)) (asymmetry (Readings.deltaP (K i) (K k)) dR) :=
  (p2_iff i k ei ek hi hk calibration).mpr
    (((gamma_one_iff k hk).mpr bk).trans ((gamma_one_iff i hi).mpr bi).symm)


include ei ek hi hk calibration in
theorem ratio (bi : Balanced i) (bk : Balanced k) :
    (Fintype.card T : ℝ) / Fintype.card S =
      ((nu k : ℝ) / nu i) * (K k / K i) * Real.exp (-dR) := by
  have g := p2_of_balance i k ei ek hi hk calibration bi bk
  have hs : (0 : ℝ) < Fintype.card S :=
    Nat.cast_pos.mpr ((count i ei).symm ▸ hi.slots)
  have ht : (0 : ℝ) < Fintype.card T :=
    Nat.cast_pos.mpr ((count k ek).symm ▸ hk.slots)
  have hv : 0 < (nu k : ℝ) / nu i :=
    div_pos (Nat.cast_pos.mpr hk.occurrences) (Nat.cast_pos.mpr hi.occurrences)
  have hex := congrArg Real.exp (show Real.log ((Fintype.card T : ℝ) / Fintype.card S) =
    Real.log ((nu k : ℝ) / nu i) + (Readings.deltaP (K i) (K k) - dR) from g)
  rw [Real.exp_log (div_pos ht hs), Readings.deltaP_ratio (K_pos i hi) (K_pos k hk),
    ← add_sub_assoc, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hv,
    Real.exp_log (div_pos (K_pos k hk) (K_pos i hi))] at hex
  exact hex

/-- A sharp test for freedom to repeat each local witness. Universal
decorrelation requires constant admitted extension counts even if all
witnesses must remain represented. One extra copy at a time suffices. -/
theorem all_positive_iff :
    (∀ r : X → ℕ, (∀ x, 0 < r x) → Balanced {i with reps := r}) ↔
      ∃ a, ∀ x, i.admitted x = a := by
  classical
  constructor
  · intro h
    have point (z : X) : i.admitted z * Fintype.card X = kept i := by
      let r := fun x : X => 1 + if x = z then 1 else 0
      have hh := h r (fun _ => Nat.add_pos_left (by decide) _)
      simp [Balanced, joint, nu, kept, r, add_mul, Finset.sum_add_distrib,
        ite_mul] at hh
      unfold kept
      nlinarith
    cases isEmpty_or_nonempty X with
    | inl empty => exact ⟨0,fun x => (empty.false x).elim⟩
    | inr ne =>
      obtain ⟨x⟩ := ne
      exact ⟨i.admitted x, fun y => Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨x⟩)
        ((point y).trans (point x).symm)⟩
  · rintro ⟨a,ha⟩ r _
    exact balanced_extensions _ ha

/-- Each class has two witnesses, with one and three possible extensions.
No extra productive restriction is imposed. All possibilities occur. -/
def left : ClassData Bool :=
  ⟨fun b => if b then 3 else 1, fun b => if b then 3 else 1,
   fun b => if b then 3 else 1, fun _ => le_rfl⟩

def right : ClassData Bool :=
  {left with reps := fun b => if b then 1 else 3}

theorem counter_counts :
    nu left = 4 ∧ nu right = 4 ∧ theta left = 4 ∧ theta right = 4 ∧
    kept left = 4 ∧ kept right = 4 ∧ joint left = 10 ∧ joint right = 6 := by
  decide

theorem p1_without_p2 :
    Proportional (Real.log ((nu right : ℝ) / nu left))
      (Real.log ((Fintype.card Bool : ℝ) / Fintype.card Bool)) 0 ∧
    q left = 1 ∧ q right = 1 ∧
    ¬ BiasedOccupancy (Real.log ((Fintype.card (Pairs right) : ℝ) /
      Fintype.card (Pairs left))) (Real.log ((nu right : ℝ) / nu left))
        (asymmetry (Readings.deltaP (K left) (K right)) 0) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := counter_counts
  rw [count right (Equiv.refl _), count left (Equiv.refl _)]
  norm_num [Proportional, BiasedOccupancy, asymmetry, Readings.deltaP, K, Readings.K,
    q, a,b,c,d,e,f,g,h]

/-- Special case of a productive restriction by d independent positions.
The original completion gives a constrained completion together with one
of b readings at each position. The specific factors are part of the
chosen enclosure. No occurrence or occupancy appears in these bijections. -/
def Coordinates (b d : ℕ) :=
  ∀ x, Fin (i.possible x) ≃ (Fin d → Fin b) × Fin (i.admitted x)

theorem count_coordinates {b d : ℕ} (structureMap : Coordinates i b d) :
    theta i = b^d * kept i := by
  unfold theta kept
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_congr (structureMap x)

include hi in
theorem log_retained_fraction {b d : ℕ} (structureMap : Coordinates i b d) :
    Real.log (q i) = -(d : ℝ) * Real.log b := by
  have hp : (0 : ℝ) < kept i := Nat.cast_pos.mpr hi.remaining
  have ht : (0 : ℝ) < theta i := Nat.cast_pos.mpr hi.extensions
  rw [q, Real.log_div hp.ne' ht.ne', count_coordinates i structureMap]
  push_cast
  have hb : (b : ℝ)^d ≠ 0 := by
    rw [count_coordinates i structureMap] at ht
    push_cast at ht
    exact left_ne_zero_of_mul ht.ne'
  rw [Real.log_mul hb hp.ne', Real.log_pow]
  ring

include hi hk in
/-- With a common elementary productive constraint C = log b and
oriented distinguishability λ = dₖ − dᵢ, counting the coordinates
supplies the calibration. Its physical interpretation remains separate. -/
theorem coordinate_calibration {b di dk : ℕ}
    (s : Coordinates i b di) (t : Coordinates k b dk) :
    Real.log b * ((dk : ℝ) - di) = Real.log (q i) - Real.log (q k) := by
  rw [log_retained_fraction i hi s, log_retained_fraction k hk t]
  ring

include ei ek hi hk in
/-- In this finite model the P2 formula follows from two decompositions
into independently specified count families and repeated local symmetry.
No P1, P2, fitted retention or record-level ratio premise is used. -/
theorem p2_coordinates {b di dk ri rk : ℕ} (hb : 0 < b)
    (s : Coordinates i b di) (t : Coordinates k b dk)
    (fi : ∀ x, i.reps x = ri) (fk : ∀ y, k.reps y = rk) :
    0 ≤ Real.log b ∧
    BiasedOccupancy (Real.log ((Fintype.card T : ℝ) / Fintype.card S))
      (Real.log ((nu k : ℝ) / nu i))
      (asymmetry (Readings.deltaP (K i) (K k)) (Real.log b * ((dk : ℝ) - di))) := by
  have one : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨Real.log_nonneg one, p2_of_balance i k ei ek hi hk
    (coordinate_calibration i k hi hk s t)
    (balanced_repetitions i fi) (balanced_repetitions k fk)⟩

end R2D.PartI.Occupied
