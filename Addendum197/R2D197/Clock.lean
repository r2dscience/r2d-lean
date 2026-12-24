import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Ranking two readings by a single common ratio

The order parameter is positive. The readings and their differences may have
either sign. No physical clock or transformation law is assumed.
-/

namespace R2D197.Clock

variable {E : Type*}

/-- The arguments p and m give the plus and minus readings of each mark. -/
def weighted (p m : E → ℝ) (a b : ℝ) (i : E) := a * p i + b * m i

def score (p m : E → ℝ) (r : ℝ) (i : E) := p i + r * m i

def before (f : E → ℝ) (i j : E) : Prop := f i < f j

variable {p m : E → ℝ} {a b r r₀ : ℝ}

theorem factor (p m : E → ℝ) (ha : 0 < a) (b : ℝ) (i : E) :
    weighted p m a b i = a * score p m (b / a) i := by
  rw [weighted, score, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha.ne']

/-- A common positive rescaling leaves every pair comparison unchanged. -/
theorem ratio_order (p m : E → ℝ) (ha : 0 < a) (b : ℝ) :
    before (weighted p m a b) = before (score p m (b / a)) := by
  funext i j
  apply propext
  rw [before, before, factor p m ha, factor p m ha, mul_lt_mul_left ha]

theorem positive_weights_iff (p m : E → ℝ) (R : E → E → Prop) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ R = before (weighted p m a b)) ↔
      ∃ r : ℝ, 0 < r ∧ R = before (score p m r) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b / a, div_pos hb ha, ratio_order p m ha b⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨1, r, one_pos, hr, by rw [ratio_order p m one_pos, div_one]⟩

/-- A single positive ratio must pass every adjacent test. -/
theorem adjacent_iff (p m : E → ℝ) (w : List E) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ w.Pairwise (before (weighted p m a b))) ↔
      ∃ r : ℝ, 0 < r ∧ w.Chain' (fun i j => 0 < (p j - p i) + r * (m j - m i)) := by
  have step (r : ℝ) : (fun i j => 0 < (p j - p i) + r * (m j - m i)) =
      before (score p m r) := by
    funext i j
    apply propext
    rw [show p j - p i + r * (m j - m i) = score p m r j - score p m r i by
      unfold score
      ring, sub_pos, before]
  have trans (f : E → ℝ) : IsTrans E (before f) := ⟨fun _ _ _ => lt_trans⟩
  constructor
  · rintro ⟨a, b, ha, hb, hw⟩
    refine ⟨b / a, div_pos hb ha, ?_⟩
    rw [step, ← ratio_order p m ha]
    exact hw.chain'
  · rintro ⟨r, hr, hw⟩
    rw [step, List.chain'_iff_pairwise] at hw
    exact ⟨1, r, one_pos, hr, by rwa [ratio_order p m one_pos, div_one]⟩

/-- Subtracting a shared tie leaves a multiple of the minus reading. -/
theorem from_tie (p m : E → ℝ) (r₀ r : ℝ) (i : E) :
    score p m r i = score p m r₀ i + (r - r₀) * m i := by
  unfold score
  ring

theorem above_tie (ht : ∀ i j, score p m r₀ i = score p m r₀ j) (hr : r₀ < r) :
    before (score p m r) = before m := by
  funext i j
  apply propext
  rw [before, before, from_tie p m r₀ r i, from_tie p m r₀ r j, ht i j,
    add_lt_add_iff_left, mul_lt_mul_left (sub_pos.mpr hr)]

theorem below_tie (ht : ∀ i j, score p m r₀ i = score p m r₀ j) (hr : r < r₀) :
    before (score p m r) = flip (before m) := by
  funext i j
  apply propext
  change score p m r i < score p m r j ↔ m j < m i
  rw [from_tie p m r₀ r i, from_tie p m r₀ r j, ht i j,
    add_lt_add_iff_left, mul_lt_mul_left_of_neg (sub_neg.mpr hr)]

/-- Each distinct pair must be strictly compared by the same positive weights. -/
def strictRankings (p m : E → ℝ) : Set (E → E → Prop) :=
  {R | (∀ i j, i ≠ j → R i j ∨ R j i) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ R = before (weighted p m a b)}

/-- With at least two marks a common tie cannot itself be a strict order. -/
theorem only_two [Nontrivial E] (ht : ∀ i j, score p m r₀ i = score p m r₀ j) :
    strictRankings p m ⊆ {before m, flip (before m)} := by
  rintro R ⟨hstrict, hw⟩
  obtain ⟨r, _, rfl⟩ := (positive_weights_iff p m R).mp hw
  rcases lt_trichotomy r r₀ with h | h | h
  · exact Or.inr (below_tie ht h)
  · subst r
    obtain ⟨i, j, hij⟩ := exists_pair_ne E
    rcases hstrict i j hij with hlt | hgt
    · exact False.elim ((ht i j).not_lt hlt)
    · exact False.elim ((ht j i).not_lt hgt)
  · exact Or.inl (above_tie ht h)

/-- Both orders are attained by r₀ + 1 and r₀ / 2. They are distinct. -/
theorem exactly_two [Nontrivial E] (hpos : 0 < r₀)
    (ht : ∀ i j, score p m r₀ i = score p m r₀ j) (hm : Function.Injective m) :
    strictRankings p m = {before m, flip (before m)} ∧ before m ≠ flip (before m) := by
  have hcmp (i j : E) (hij : i ≠ j) : before m i j ∨ before m j i :=
    lt_or_gt_of_ne (hm.ne hij)
  refine ⟨Set.Subset.antisymm (only_two ht) ?_, ?_⟩
  · intro R hR
    rcases Set.mem_insert_iff.mp hR with rfl | h
    · exact ⟨hcmp, (positive_weights_iff p m _).mpr
        ⟨r₀ + 1, add_pos hpos one_pos, (above_tie ht (lt_add_one r₀)).symm⟩⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨fun i j h => (hcmp i j h).symm, (positive_weights_iff p m _).mpr
        ⟨r₀ / 2, half_pos hpos, (below_tie ht (half_lt_self hpos)).symm⟩⟩
  · intro he
    obtain ⟨i, j, hij⟩ := exists_pair_ne E
    have hs : before m i j ↔ before m j i := Iff.of_eq (congrFun (congrFun he i) j)
    rcases hcmp i j hij with h | h
    · exact lt_asymm h (hs.mp h)
    · exact lt_asymm h (hs.mpr h)

end R2D197.Clock
