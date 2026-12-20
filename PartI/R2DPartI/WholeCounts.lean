import R2DPartI.ReplacementBalance
import R2DPartI.Readings

/-!
# Counting complete divisions at two resolutions

The enclosing comparison supplies a nonempty catalogue of allowed rows.
A possibility is tagged by its row and position therein. The two possible
class counts W and the two possible slot counts Θ sum over the catalogue.
A realization is any nonempty list drawn from it, with repeats allowed.
Its counts sum only over the chosen rows. This is a free concatenation
model. Restricted successions require separate arguments.

Both classes are readable in each row. Which positions count as realized
occurrences and which as occupied slots are separate physical inputs.
No frequency of selection of the rows, or of the individual alternatives
in them, is prescribed. The catalogue of slots here is already effective,
with no further retention correction.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.WholeCounts
open ReplacementBalance Realization

variable {B : Type}

/-- Two counts, one for each class of a fixed comparison. -/
structure Counts (B : Type) where
  i : B → ℕ
  k : B → ℕ

def Allowed (rows xs : List B) : Prop :=
  xs ≠ [] ∧ ∀ b ∈ xs, b ∈ rows

def Live (c : Counts B) (rows : List B) : Prop :=
  ∀ b ∈ rows, 0 < c.i b ∧ 0 < c.k b

/-- Directed logarithmic difference in a list, possible or actual. -/
def delta (c : Counts B) (xs : List B) : ℝ :=
  Real.log ((total c.k xs : ℝ) / total c.i xs)

/-- A test requiring just the counts of pairs of permitted whole rows. -/
def Common (c : Counts B) (rows : List B) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, c.k a * c.i b = c.k b * c.i a

variable {rows xs : List B} {c o s : Counts B}

theorem positive (h : Live c rows) (x : Allowed rows xs) :
    0 < total c.i xs ∧ 0 < total c.k xs := by
  cases xs with
  | nil => exact (x.1 rfl).elim
  | cons b bs =>
    obtain ⟨hi,hk⟩ := h b (x.2 b List.mem_cons_self)
    simp only [total, List.map_cons, List.sum_cons]
    exact ⟨Nat.add_pos_left hi _, Nat.add_pos_left hk _⟩

private theorem extend_cross {u v : ℕ} (within : ∀ b ∈ xs, b ∈ rows)
    (same : ∀ b ∈ rows, u * c.i b = c.k b * v) :
    u * total c.i xs = total c.k xs * v := by
  induction xs with
  | nil => simp [total]
  | cons b bs ih =>
    have head := same b (within b List.mem_cons_self)
    have tail := ih (fun a ha => within a (List.mem_cons_of_mem _ ha))
    simp only [total, List.map_cons, List.sum_cons, mul_add, add_mul] at tail ⊢
    rw [head, tail]

theorem cross (h : Common c rows) (x : Allowed rows xs) :
    total c.k xs * total c.i rows = total c.k rows * total c.i xs := by
  symm
  apply extend_cross (c := c) (rows := rows) x.2
  intro b hb
  have one := extend_cross (c := c) (xs := rows) (rows := rows)
    (fun _ h' => h') (h b hb)
  exact one.symm

theorem row_iff (h : Live c rows) {a b : B} (ha : a ∈ rows) (hb : b ∈ rows) :
    delta c [a] = delta c [b] ↔ c.k a * c.i b = c.k b * c.i a := by
  have ai : (0 : ℝ) < c.i a := Nat.cast_pos.mpr (h a ha).1
  have bi : (0 : ℝ) < c.i b := Nat.cast_pos.mpr (h b hb).1
  have ak : (0 : ℝ) < c.k a := Nat.cast_pos.mpr (h a ha).2
  have bk : (0 : ℝ) < c.k b := Nat.cast_pos.mpr (h b hb).2
  simp only [delta, total, List.map_singleton, List.sum_singleton]
  rw [Real.log_injOn_pos.eq_iff (div_pos ak ai) (div_pos bk bi),
    div_eq_div_iff ai.ne' bi.ne']
  norm_cast

theorem delta_eq (h : Live c rows) (same : Common c rows) (x : Allowed rows xs) :
    delta c xs = delta c rows := by
  have whole : Allowed rows rows := by
    refine ⟨?_, fun _ hb => hb⟩
    rintro rfl
    exact x.1 (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => by
      simpa using x.2 b hb))
  unfold delta
  apply congrArg Real.log
  apply (div_eq_div_iff (Nat.cast_pos.mpr (positive h x).1 : (0 : ℝ) < _).ne'
    (Nat.cast_pos.mpr (positive h whole).1 : (0 : ℝ) < _).ne').mpr
  exact_mod_cast cross same x

private theorem one {a : B} (ha : a ∈ rows) : Allowed rows [a] :=
  ⟨List.cons_ne_nil _ _, by intro b hb; rwa [List.mem_singleton.mp hb]⟩

/-- Exact P1 for every allowed list is equivalent to a common class
ratio for the complete divisions. -/
theorem occurrence_iff (h : Live o rows) :
    (∀ xs, Allowed rows xs → Proportional (delta o xs) (delta o rows) 0) ↔
      Common o rows := by
  simp only [Proportional, abs_nonpos_iff, sub_eq_zero]
  constructor
  · intro all a ha b hb
    exact (row_iff h ha hb).mp ((all [a] (one ha)).trans (all [b] (one hb)).symm)
  · exact fun same _ x => delta_eq h same x

/-- The enclosing comparison fixes the possibility difference using
K = Θ/W at each endpoint. -/
def bias (o s : Counts B) (rows : List B) : ℝ :=
  Readings.deltaP (Readings.K (total o.i rows) (total s.i rows))
    (Readings.K (total o.k rows) (total s.k rows))

theorem calibration (ne : rows ≠ []) (ho : Live o rows) (hs : Live s rows) :
    delta o rows + asymmetry (bias o s rows) 0 = delta s rows := by
  have whole : Allowed rows rows := ⟨ne, fun _ hb => hb⟩
  obtain ⟨oi,ok⟩ := positive ho whole
  obtain ⟨si,sk⟩ := positive hs whole
  have i : (0 : ℝ) < total o.i rows := Nat.cast_pos.mpr oi
  have k : (0 : ℝ) < total o.k rows := Nat.cast_pos.mpr ok
  rw [asymmetry, sub_zero, delta, Real.log_div k.ne' i.ne']
  exact Readings.directional_identity i k (Nat.cast_pos.mpr si) (Nat.cast_pos.mpr sk)

/-- Exact P1 and P2 at a prescribed pair of positive readings. -/
def Both (o s : Counts B) (rows xs : List B) : Prop :=
  Proportional (delta o xs) (delta o rows) 0 ∧
  BiasedOccupancy (delta s xs) (delta o xs) (asymmetry (bias o s rows) 0)

/-- Calibrated comparison. This also applies with nonzero retention if
the effective slot catalogue has an independently established ratio. -/
theorem calibrated_iff {p r : ℝ} (cal : delta o rows + asymmetry p r = delta s rows) :
    (Proportional (delta o xs) (delta o rows) 0 ∧
      BiasedOccupancy (delta s xs) (delta o xs) (asymmetry p r)) ↔
    delta o xs = delta o rows ∧ delta s xs = delta s rows := by
  simp only [Proportional, abs_nonpos_iff, sub_eq_zero, BiasedOccupancy]
  exact and_congr_right fun h => by rw [h, cal]

/-- The two class ratios must separately be invariant among complete
divisions. Equal use of alternatives within a class is unnecessary. -/
theorem both_iff (ne : rows ≠ []) (ho : Live o rows) (hs : Live s rows) :
    (∀ xs, Allowed rows xs → Both o s rows xs) ↔ Common o rows ∧ Common s rows := by
  simp only [Both, calibrated_iff (calibration ne ho hs)]
  constructor
  · intro all
    constructor
    · intro a ha b hb
      exact (row_iff ho ha hb).mp ((all [a] (one ha)).1.trans (all [b] (one hb)).1.symm)
    · intro a ha b hb
      exact (row_iff hs ha hb).mp ((all [a] (one ha)).2.trans (all [b] (one hb)).2.symm)
  · exact fun same _ x => ⟨delta_eq ho same.1 x, delta_eq hs same.2 x⟩


/-- When a complete division is repeated, the two ratios stay fixed. -/
theorem delta_repeat (c : Counts B) (a : B) {n : ℕ} (hn : 0 < n) :
    delta c (List.replicate n a) = delta c [a] := by
  rw [delta, repeat_ratio c.i c.k a hn]
  simp [delta, total]

/-- Resolution uses the total number of occurrences. The two discrepancies
must both be small throughout the allowed family above the threshold. -/
def Uniform (o s : Counts B) (rows : List B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ xs, Allowed rows xs →
    N ≤ total o.i xs + total o.k xs →
      Proportional (delta o xs) (delta o rows) ε ∧
      |delta s xs - (delta o xs + asymmetry (bias o s rows) 0)| ≤ ε

/-- If a row disagrees, no resolution threshold can hide its repetitions. -/
theorem forced (ho : Live o rows) (u : Uniform o s rows)
    {a : B} (ha : a ∈ rows) : Both o s rows [a] := by
  have small : ∀ ε : ℝ, 0 < ε →
      |delta o [a] - delta o rows| ≤ ε ∧
      |delta s [a] - (delta o [a] + asymmetry (bias o s rows) 0)| ≤ ε := by
    intro ε he
    obtain ⟨N, hN⟩ := u ε he
    have rep : Allowed rows (List.replicate (N+1) a) := by
      constructor
      · simp
      · intro b hb
        rw [(List.mem_replicate.mp hb).2]
        exact ha
    have many : N ≤ total o.i (List.replicate (N+1) a) := by
      simp only [total, List.map_replicate, List.sum_replicate, smul_eq_mul]
      exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ (ho a ha).1)
    have bounds := hN _ rep (many.trans (Nat.le_add_right _ _))
    rwa [delta_repeat _ _ (Nat.succ_pos N), delta_repeat _ _ (Nat.succ_pos N)] at bounds
  constructor
  · unfold Proportional
    apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add]
    exact (small ε he).1
  · apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add]
    exact (small ε he).2

/-- Uniform approximation at every positive tolerance is no weaker than
exact invariance of the two ratios in this freely repeatable model. -/
theorem uniform_iff (ne : rows ≠ []) (ho : Live o rows) (hs : Live s rows) :
    Uniform o s rows ↔ Common o rows ∧ Common s rows := by
  constructor
  · intro u
    have matchRow : ∀ a ∈ rows, delta o [a] = delta o rows ∧ delta s [a] = delta s rows :=
      fun _ ha => (calibrated_iff (calibration ne ho hs)).mp (forced ho u ha)
    constructor
    · intro a ha b hb
      exact (row_iff ho ha hb).mp ((matchRow a ha).1.trans (matchRow b hb).1.symm)
    · intro a ha b hb
      exact (row_iff hs ha hb).mp ((matchRow a ha).2.trans (matchRow b hb).2.symm)
  · intro common ε he
    refine ⟨0, ?_⟩
    intro xs x _
    obtain ⟨p1,p2⟩ := (both_iff ne ho hs).mpr common xs x
    exact ⟨le_trans p1 he.le, by rw [show _ = _ from p2, sub_self, abs_zero]; exact he.le⟩

end R2D.PartI.WholeCounts
