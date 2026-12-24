import R2D197.Alternative
import R2D197.Rank

/-!
# Positive weights and the complete cancellation criterion

Adjoin coordinate unit rows to enforce positivity. Removing those rows
from any cancellation leaves a nonempty list with nonpositive total in
each coordinate. For equal-total profiles every such inequality is tight.
-/

namespace R2D197.Alternative

variable {ι κ : Type*}

private def augment [DecidableEq ι] (d : κ → ι → ℤ) : κ ⊕ ι → ι → ℤ
  | .inl i => d i
  | .inr j => fun k => if j = k then 1 else 0

private theorem drop_units [DecidableEq ι] (d : κ → ι → ℤ) (l : List (κ ⊕ ι)) (j : ι) :
    ((l.filterMap Sum.getLeft?).map (fun i => d i j)).sum ≤
      (l.map (fun r => augment d r j)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    rcases r with i | k
    · simpa [Sum.getLeft?, augment] using add_le_add_left ih (d i j)
    · simp only [List.filterMap_cons, Sum.getLeft?, List.map_cons, List.sum_cons,
        show augment d (.inr k) j = (if k = j then 1 else 0) from rfl]
      split <;> omega

private theorem keeps_row [DecidableEq ι] (d : κ → ι → ℤ) (l : List (κ ⊕ ι))
    (hl : l ≠ []) (hz : ∀ j, (l.map (fun r => augment d r j)).sum = 0) :
    l.filterMap Sum.getLeft? ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons r l =>
    rcases r with i | j
    · simp [Sum.getLeft?]
    · intro hempty
      have he : l.filterMap Sum.getLeft? = [] := by simpa [Sum.getLeft?] using hempty
      have h := drop_units d l j
      rw [he, List.map_nil, List.sum_nil] at h
      have hj := hz j
      rw [List.map_cons, List.sum_cons, show augment d (.inr j) j = 1 by simp [augment]] at hj
      omega

/-- Positive integer weights realize every strict row inequality precisely
when no nonempty list of rows has a componentwise nonpositive sum. -/
theorem positive_gordan [Fintype ι] [Fintype κ] (d : κ → ι → ℤ) :
    (∃ w : ι → ℤ, (∀ j, 0 < w j) ∧ ∀ i, 0 < ∑ j, d i j * w j) ↔
      ¬ ∃ l : List κ, l ≠ [] ∧ ∀ j, (l.map (fun i => d i j)).sum ≤ 0 := by
  classical
  constructor
  · rintro ⟨w, hw, hrow⟩ ⟨l, hl, hnonpos⟩
    have hpos : 0 < (l.map (fun i => ∑ j, d i j * w j)).sum := by
      apply List.sum_pos
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact hrow i
      · simpa using hl
    rw [total] at hpos
    exact (not_le.mpr hpos) (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hnonpos j) (hw j).le)
  · intro h
    have haug : ¬ ∃ l : List (κ ⊕ ι), l ≠ [] ∧
        ∀ j, (l.map (fun r => augment d r j)).sum = 0 := by
      rintro ⟨l, hl, hz⟩
      exact h ⟨l.filterMap Sum.getLeft?, keeps_row d l hl hz,
        fun j => (drop_units d l j).trans_eq (hz j)⟩
    obtain ⟨w, hw⟩ := (gordan (augment d)).mpr haug
    refine ⟨w, ?_, fun i => hw (.inl i)⟩
    intro j
    simpa [augment, ite_mul] using hw (.inr j)

section Profiles

variable {α : Type} [Fintype α] (labels : List α)
  (nd : labels.Nodup) (cover : ∀ j, j ∈ labels)

include nd cover

/-- A list containing every coordinate once computes the usual dot product. -/
theorem score_eq_sum (w x : α → ℕ) :
    score labels w x = ∑ j, w j * x j := by
  classical
  have h : labels.toFinset = Finset.univ := by ext j; simp [cover]
  rw [← h, List.sum_toFinset _ nd]
  clear h cover nd
  induction labels with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-- Signed differences faithfully encode strict comparisons of natural
scores. Subtraction is performed after the cast to integers. -/
theorem score_lt_iff (w x y : α → ℕ) :
    score labels w x < score labels w y ↔ 0 < ∑ j, ((y j : ℤ) - x j) * w j := by
  rw [score_eq_sum labels nd cover, score_eq_sum labels nd cover, ← Int.ofNat_lt]
  simp only [Nat.cast_sum, Nat.cast_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, sub_pos, mul_comm]

/-- A family of comparisons can encode, for example, adjacent pairs in a
proposed ranking. One positive natural weighting must work for every pair. -/
theorem ranking_iff [Fintype κ] (x y : κ → α → ℕ) :
    (∃ w : α → ℕ, (∀ j, 0 < w j) ∧ ∀ i, score labels w (x i) < score labels w (y i)) ↔
      ¬ ∃ l : List κ, l ≠ [] ∧ ∀ j, (l.map (fun i => (y i j : ℤ) - x i j)).sum ≤ 0 := by
  rw [← positive_gordan (fun i j => (y i j : ℤ) - x i j)]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨fun j => w j, fun j => Nat.cast_pos.mpr (hw j),
      fun i => (score_lt_iff labels nd cover w (x i) (y i)).mp (hs i)⟩
  · rintro ⟨w, hw, hs⟩
    refine ⟨fun j => (w j).toNat, ?_, ?_⟩
    · intro j
      change 0 < (w j).toNat
      have := hw j
      omega
    · intro i
      apply (score_lt_iff labels nd cover _ _ _).mpr
      simpa only [Int.toNat_of_nonneg (hw _).le] using hs i

/-- If the endpoints of each comparison have equal total counts, every
nonpositive obstruction gives exact equality in every coordinate. -/
theorem balanced_ranking_iff [Fintype κ] (x y : κ → α → ℕ)
    (equal : ∀ i, ∑ j, x i j = ∑ j, y i j) :
    (∃ w : α → ℕ, (∀ j, 0 < w j) ∧ ∀ i, score labels w (x i) < score labels w (y i)) ↔
      ¬ ∃ l : List κ, l ≠ [] ∧ ∀ j, (l.map (fun i => (y i j : ℤ) - x i j)).sum = 0 := by
  rw [ranking_iff labels nd cover x y]
  constructor
  · rintro h ⟨l, hl, heq⟩
    exact h ⟨l, hl, fun j => (heq j).le⟩
  · rintro h ⟨l, hl, hle⟩
    let d := fun i j => (y i j : ℤ) - x i j
    have hz (i : κ) : ∑ j, d i j = 0 := by
      simp only [d, Finset.sum_sub_distrib, ← Nat.cast_sum, equal i, sub_self]
    have hsum : ∑ j, (l.map (fun i => d i j)).sum = 0 := by
      simpa [hz] using (total d (fun _ => 1) l).symm
    have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hle j)).mp hsum
    exact h ⟨l, hl, fun j => hall j (Finset.mem_univ j)⟩

end Profiles

end R2D197.Alternative
