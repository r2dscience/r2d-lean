import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Addendum 197, Theorem 197.5. The two-coordinate sweep

Keep a strict order as the set of all ordered pairs in that order. For each
pair oriented by increasing first coordinate, its slope determines which
of the two directions the score takes. The slopes with positive sign form a
nonempty initial segment or the complement of one. The minimum slope
distinguishes the two families, including the two extreme orders.
-/

namespace R2D197.Sweep

open Finset

/-- A slope is positive for the setting when this expression is positive. -/
def form (u v : ℤ) (s : ℚ) : ℚ := u + v * s

/-- Every slope has a strict sign and exactly the slopes in P are positive. -/
def Matches (S P : Finset ℚ) (u v : ℤ) : Prop :=
  P ⊆ S ∧ ∀ s ∈ S, (s ∈ P → 0 < form u v s) ∧ (s ∉ P → form u v s < 0)

/-- The initial segment ending at t. -/
def initial (S : Finset ℚ) (t : ℚ) : Finset ℚ := S.filter (· ≤ t)

/-- The two orientations of each nonempty initial segment. -/
def profiles (S : Finset ℚ) : Finset (Finset ℚ) :=
  S.image (initial S) ∪ S.image (fun t => S \ initial S t)

variable {S P : Finset ℚ} {u v : ℤ}

/-- Each initial segment has a unique last element. -/
theorem initial_inj (S : Finset ℚ) : Set.InjOn (initial S) ↑S := by
  intro a ha b hb hab
  have a_mem : a ∈ initial S a := mem_filter.mpr ⟨ha, le_rfl⟩
  have b_mem : b ∈ initial S b := mem_filter.mpr ⟨hb, le_rfl⟩
  rw [hab] at a_mem
  rw [← hab] at b_mem
  exact le_antisymm (mem_filter.mp a_mem).2 (mem_filter.mp b_mem).2

theorem card_profiles (S : Finset ℚ) : (profiles S).card = 2 * S.card := by
  have inj : Set.InjOn (fun t => S \ initial S t) ↑S := by
    intro a ha b hb hab
    apply initial_inj S ha hb
    have h := congrArg (fun P => S \ P) hab
    simpa only [initial, Finset.sdiff_sdiff_eq_self (filter_subset _ _)] using h
  have disj : Disjoint (S.image (initial S)) (S.image (fun t => S \ initial S t)) := by
    apply disjoint_left.mpr
    intro P h₁ h₂
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h₁
    obtain ⟨b, hb, he⟩ := mem_image.mp h₂
    have hs : S.Nonempty := ⟨a, ha⟩
    have hm : S.min' hs ∈ initial S a := mem_filter.mpr ⟨S.min'_mem hs, S.min'_le _ ha⟩
    rw [← he] at hm
    exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨S.min'_mem hs, S.min'_le _ hb⟩)
  unfold profiles
  rw [card_union_of_disjoint disj, card_image_of_injOn (initial_inj S),
    card_image_of_injOn inj, two_mul]

/-- A rational cut can be put just beyond t, also when t is the largest slope. -/
theorem gap_after (S : Finset ℚ) (t : ℚ) :
    ∃ r : ℚ, t < r ∧ ∀ s ∈ S, t < s → r < s := by
  let above := S.filter (t < ·)
  by_cases h : above.Nonempty
  · have ht : t < above.min' h := (mem_filter.mp (above.min'_mem h)).2
    let r := (t + above.min' h) / 2
    have htr : t < r := by dsimp [r]; linarith only [ht]
    have hr : r < above.min' h := by dsimp [r]; linarith only [ht]
    exact ⟨r, htr, fun s hs hts => hr.trans_le (above.min'_le s (mem_filter.mpr ⟨hs, hts⟩))⟩
  · obtain ⟨r, hr⟩ := exists_gt t
    exact ⟨r, hr, fun s hs hts => (h ⟨s, mem_filter.mpr ⟨hs, hts⟩⟩).elim⟩

/-- Clear the positive denominator of the rational cut. -/
theorem cut_form (r s : ℚ) :
    form r.num (-(r.den : ℤ)) s = (r - s) * r.den := by
  have hp : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have e : (r.num : ℚ) = r * r.den := (div_eq_iff hp.ne').mp r.num_div_den
  rw [form, Int.cast_neg, Int.cast_natCast, e]
  ring

theorem initial_realized (S : Finset ℚ) (t : ℚ) :
    ∃ u v : ℤ, Matches S (initial S t) u v := by
  obtain ⟨r, htr, hr⟩ := gap_after S t
  have hp : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r.num, -(r.den : ℤ), filter_subset _ _, ?_⟩
  intro s hs
  rw [cut_form]
  constructor
  · intro hm
    exact mul_pos (sub_pos.mpr (lt_of_le_of_lt (mem_filter.mp hm).2 htr)) hp
  · intro hn
    have hts : t < s := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hs, h⟩)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hr s hs hts)) hp

theorem reverse_matches (h : Matches S P u v) : Matches S (S \ P) (-u) (-v) := by
  refine ⟨sdiff_subset, ?_⟩
  intro s hs
  have e : form (-u) (-v) s = -form u v s := by
    rw [form, form, Int.cast_neg, Int.cast_neg]
    ring
  rw [e]
  constructor
  · intro hm
    exact neg_pos.mpr ((h.2 s hs).2 (mem_sdiff.mp hm).2)
  · intro hn
    have hm : s ∈ P := by
      by_contra hnp
      exact hn (mem_sdiff.mpr ⟨hs, hnp⟩)
    exact neg_neg_of_pos ((h.2 s hs).1 hm)

/-- A positive minimum makes the positive slopes a nonempty initial segment.
An affine function positive at both endpoints is positive between them. -/
theorem initial_of_min (hs : S.Nonempty) (h : Matches S P u v) (hm : S.min' hs ∈ P) :
    ∃ t ∈ S, initial S t = P := by
  have hp : P.Nonempty := ⟨_, hm⟩
  let t := P.max' hp
  have ht : t ∈ P := P.max'_mem hp
  refine ⟨t, h.1 ht, ?_⟩
  ext s
  rw [initial, mem_filter]
  constructor
  · rintro ⟨hS, hst⟩
    by_contra hn
    have hn' := (h.2 s hS).2 hn
    rcases le_total 0 (v : ℚ) with hv | hv
    · have hle := mul_le_mul_of_nonneg_left (S.min'_le _ hS) hv
      exact (not_lt_of_ge (le_trans ((h.2 _ (S.min'_mem hs)).1 hm).le
        (add_le_add_left hle (u : ℚ)))) hn'
    · have hle := mul_le_mul_of_nonpos_left hst hv
      exact (not_lt_of_ge (le_trans ((h.2 _ (h.1 ht)).1 ht).le
        (add_le_add_left hle (u : ℚ)))) hn'
  · intro hP
    exact ⟨h.1 hP, P.le_max' _ hP⟩

/-- The finite list includes exactly the strict sign profiles of integer settings. -/
theorem mem_profiles_iff (hs : S.Nonempty) :
    P ∈ profiles S ↔ ∃ u v : ℤ, Matches S P u v := by
  rw [profiles, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
    · exact initial_realized S t
    · obtain ⟨a, b, h⟩ := initial_realized S t
      exact ⟨-a, -b, reverse_matches h⟩
  · rintro ⟨a, b, h⟩
    by_cases hm : S.min' hs ∈ P
    · exact Or.inl (initial_of_min hs h hm)
    · have hmin := mem_sdiff.mpr ⟨S.min'_mem hs, hm⟩
      obtain ⟨t, ht, he⟩ := initial_of_min hs (reverse_matches h) hmin
      exact Or.inr ⟨t, ht, by rw [he, Finset.sdiff_sdiff_eq_self h.1]⟩

/-! ## Lifting sign profiles to strict orders of the labels -/

variable {ι : Type*} (p q : ι → ℚ)

def score (u v : ℤ) (i : ι) : ℚ := u * p i + v * q i

def slope (i j : ι) : ℚ := (q j - q i) / (p j - p i)

/-- The score change is the positive horizontal displacement times the sign test. -/
theorem score_change {i j : ι} (hij : p i < p j) (u v : ℤ) :
    score p q u v j - score p q u v i = (p j - p i) * form u v (slope p q i j) := by
  have hn := (sub_pos.mpr hij).ne'
  unfold score form slope
  rw [mul_add, mul_left_comm (p j - p i) (v : ℚ), mul_div_cancel₀ _ hn]
  ring

theorem score_lt_iff {i j : ι} (hij : p i < p j) (u v : ℤ) :
    score p q u v i < score p q u v j ↔ 0 < form u v (slope p q i j) := by
  rw [← sub_pos, score_change p q hij, mul_pos_iff_of_pos_left (sub_pos.mpr hij)]

variable [Fintype ι]

/-- Repeated slopes are counted just once. -/
def slopes : Finset ℚ :=
  (univ.filter (fun z : ι × ι => p z.1 < p z.2)).image
    (fun z => slope p q z.1 z.2)

theorem mem_slopes_iff {s : ℚ} :
    s ∈ slopes p q ↔ ∃ i j, p i < p j ∧ slope p q i j = s := by
  simp [slopes]

theorem slopes_nonempty [Nontrivial ι] (hp : Function.Injective p) :
    (slopes p q).Nonempty := by
  obtain ⟨i, j, h⟩ := exists_pair_ne ι
  rcases ne_iff_lt_or_gt.mp (hp.ne h) with hij | hji
  · exact ⟨_, (mem_slopes_iff p q).mpr ⟨i, j, hij, rfl⟩⟩
  · exact ⟨_, (mem_slopes_iff p q).mpr ⟨j, i, hji, rfl⟩⟩

/-- Decode the positive slopes as a relation on *all* ordered pairs. -/
def ranking (P : Finset ℚ) : Finset (ι × ι) :=
  univ.filter fun z =>
    (p z.1 < p z.2 ∧ slope p q z.1 z.2 ∈ P) ∨
    (p z.2 < p z.1 ∧ slope p q z.2 z.1 ∉ P)

theorem mem_ranking_forward {i j : ι} (hij : p i < p j) :
    (i, j) ∈ ranking p q P ↔ slope p q i j ∈ P := by
  simp [ranking, hij, not_lt_of_gt hij]

theorem mem_ranking_backward {i j : ι} (hij : p i < p j) :
    (j, i) ∈ ranking p q P ↔ slope p q i j ∉ P := by
  simp [ranking, hij, not_lt_of_gt hij]

theorem ranking_compare {i j : ι} (hij : p i < p j)
    (h : Matches (slopes p q) P u v) :
    (slope p q i j ∈ P ∧ score p q u v i < score p q u v j) ∨
    (slope p q i j ∉ P ∧ score p q u v j < score p q u v i) := by
  have hm := h.2 _ ((mem_slopes_iff p q).mpr ⟨i, j, hij, rfl⟩)
  by_cases hs : slope p q i j ∈ P
  · exact Or.inl ⟨hs, (score_lt_iff p q hij u v).mpr (hm.1 hs)⟩
  · right
    refine ⟨hs, ?_⟩
    rw [← sub_neg, score_change p q hij]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hij) (hm.2 hs)

theorem strict_of_matches (hp : Function.Injective p) (h : Matches (slopes p q) P u v) :
    Function.Injective (score p q u v) := by
  have distinct : ∀ i j, p i < p j → score p q u v i ≠ score p q u v j := by
    intro i j hij
    rcases ranking_compare p q hij h with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact hlt.ne
    · exact hgt.ne'
  intro i j he
  apply hp
  exact le_antisymm (le_of_not_gt fun hji => distinct j i hji he.symm)
    (le_of_not_gt fun hij => distinct i j hij he)

theorem ranking_of_matches (hp : Function.Injective p) (h : Matches (slopes p q) P u v)
    (i j : ι) :
    (i, j) ∈ ranking p q P ↔ score p q u v i < score p q u v j := by
  rcases lt_trichotomy (p i) (p j) with hij | he | hji
  · rw [mem_ranking_forward p q hij]
    rcases ranking_compare p q hij h with ⟨hs, hlt⟩ | ⟨hs, hgt⟩
    · exact iff_of_true hs hlt
    · exact iff_of_false hs (not_lt_of_gt hgt)
  · obtain rfl := hp he
    simp [ranking]
  · rw [mem_ranking_backward p q hji]
    rcases ranking_compare p q hji h with ⟨hs, hlt⟩ | ⟨hs, hgt⟩
    · exact iff_of_false (not_not.mpr hs) (not_lt_of_gt hlt)
    · exact iff_of_true hs hgt

theorem matches_of_strict (h : Function.Injective (score p q u v)) :
    Matches (slopes p q) ((slopes p q).filter fun s => 0 < form u v s) u v := by
  refine ⟨filter_subset _ _, ?_⟩
  intro s hs
  constructor
  · exact fun hm => (mem_filter.mp hm).2
  · intro hn
    have hle := le_of_not_gt (fun hpos => hn (mem_filter.mpr ⟨hs, hpos⟩))
    refine lt_of_le_of_ne hle ?_
    intro he
    obtain ⟨i, j, hij, rfl⟩ := (mem_slopes_iff p q).mp hs
    have eq := score_change p q hij u v
    rw [he, mul_zero] at eq
    exact hij.ne' (congrArg p (h (sub_eq_zero.mp eq)))

variable [DecidableEq ι]

/-- All candidate rankings, keeping the identities of the labels. -/
def rankings : Finset (Finset (ι × ι)) := (profiles (slopes p q)).image (ranking p q)

variable [Nontrivial ι]

/-- The candidates are exactly the strict orders obtained at integer settings. -/
theorem mem_rankings_iff (hp : Function.Injective p) (R : Finset (ι × ι)) :
    R ∈ rankings p q ↔ ∃ u v : ℤ, Function.Injective (score p q u v) ∧
      ∀ i j, (i, j) ∈ R ↔ score p q u v i < score p q u v j := by
  have hs := slopes_nonempty p q hp
  rw [rankings, mem_image]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨a, b, hm⟩ := (mem_profiles_iff hs).mp hP
    exact ⟨a, b, strict_of_matches p q hp hm, ranking_of_matches p q hp hm⟩
  · rintro ⟨a, b, hi, hr⟩
    have hm := matches_of_strict p q hi
    refine ⟨_, (mem_profiles_iff hs).mpr ⟨a, b, hm⟩, ?_⟩
    ext ⟨i, j⟩
    exact (ranking_of_matches p q hp hm i j).trans (hr i j).symm

/-- Theorem 197.5 for any finite set of at least two labels. The first coordinate
is injective and the second coordinate need not be a permutation. -/
theorem card_rankings (hp : Function.Injective p) :
    (rankings p q).card = 2 * (slopes p q).card := by
  have hs := slopes_nonempty p q hp
  have inj : Set.InjOn (ranking p q) ↑(profiles (slopes p q)) := by
    intro A hA B hB he
    obtain ⟨_, _, ha⟩ := (mem_profiles_iff hs).mp hA
    obtain ⟨_, _, hb⟩ := (mem_profiles_iff hs).mp hB
    ext s
    by_cases hm : s ∈ slopes p q
    · obtain ⟨i, j, hij, rfl⟩ := (mem_slopes_iff p q).mp hm
      rw [← mem_ranking_forward p q hij, he, mem_ranking_forward p q hij]
    · exact iff_of_false (fun h => hm (ha.1 h)) (fun h => hm (hb.1 h))
  rw [rankings, card_image_of_injOn inj, card_profiles]

/-- The strict orders defined directly from the scores, independently of the sweep. -/
def strictOrders : Set (Finset (ι × ι)) :=
  {R | ∃ u v : ℤ, Function.Injective (score p q u v) ∧
    ∀ i j, (i, j) ∈ R ↔ score p q u v i < score p q u v j}

/-- Exactly twice as many strict orders as distinct pair slopes occur. -/
theorem count_strict_orders (hp : Function.Injective p) :
    (strictOrders p q).ncard = 2 * (slopes p q).card := by
  classical
  have e : strictOrders p q = ↑(rankings p q) := by
    ext R
    exact (mem_rankings_iff p q hp R).symm
  rw [e, Set.ncard_coe_Finset, card_rankings p q hp]

end R2D197.Sweep
