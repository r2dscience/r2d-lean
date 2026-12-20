import R2DPartI.RecurrenceMeasure

/-!
# When calibration on pairs determines the recurrence law

Fix a finite domain of contributions before assigning measured values.
A relation E declares which pairs can be jointly compared. On those
pairs, reclassification preserves the sum, even if it changes both terms.
A test using only E determines whether these comparisons force equality
of the two complete totals for all additive readings.

The independent physical inputs are the paired comparisons and the
identification of the totals per local and enclosing unit. Neither
a fitted table nor the background increment from P5 is used.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.RecurrenceClosure
open Finset Realization RecurrenceMeasure
open scoped Classical

variable {T : Type} {E : T → T → Prop} {f g : T → ℝ}

/-- E records the admissible calibration pairs. A loop tests one entry. -/
def Paired (E : T → T → Prop) (f g : T → ℝ) : Prop :=
  ∀ i j, E i j → f i + f j = g i + g j

/-- Only three markings per entry need to be considered. -/
def Marking (E : T → T → Prop) (s : T → ℝ) : Prop :=
  (∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) ∧
  (∀ i j, E i j → s i + s j = 0)

variable [Fintype T]

/-- A condition on the specified pairs alone. -/
def Balanced (E : T → T → Prop) : Prop :=
  ∀ s : T → ℝ, Marking E s → ∑ i, s i = 0

/-- The two possible signs of a given discrepancy. At zero they cancel. -/
def signAt (d : T → ℝ) (x : ℝ) (i : T) : ℝ :=
  (if x = d i then 1 else 0) - (if x = -d i then 1 else 0)

omit [Fintype T] in
theorem marked {d : T → ℝ} (h : ∀ i j, E i j → d i + d j = 0) (x : ℝ) :
    Marking E (signAt d x) := by
  constructor
  · intro i
    unfold signAt
    split_ifs <;> norm_num
  · intro i j e
    have eq : d j = -d i := by linarith [h i j e]
    simp only [signAt, eq, neg_neg]
    ring

/-- Recover twice the discrepancy using the finite set of signed values. -/
theorem reconstruct (d : T → ℝ) (i : T) :
    ∑ x ∈ univ.image d ∪ univ.image (fun j => -d j), x * signAt d x i = 2 * d i := by
  let S := univ.image d ∪ univ.image (fun j => -d j)
  have hp : d i ∈ S := mem_union_left _ (mem_image_of_mem d (mem_univ i))
  have hn : -d i ∈ S :=
    mem_union_right _ (mem_image_of_mem (fun j => -d j) (mem_univ i))
  change ∑ x ∈ S, x * signAt d x i = 2 * d i
  simp only [signAt, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  simp [hp, hn]
  ring

theorem zero_sum (b : Balanced E) (d : T → ℝ)
    (h : ∀ i j, E i j → d i + d j = 0) : ∑ i, d i = 0 := by
  have z : ∑ i, 2 * d i = 0 := by
    simp_rw [← reconstruct d]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← mul_sum, b _ (marked h x), mul_zero]
  rw [← mul_sum] at z
  linarith

theorem totals (b : Balanced E) (h : Paired E f g) : ∑ i, f i = ∑ i, g i := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  apply zero_sum b
  intro i j e
  linarith [h i j e]

/-- If the test fails, perturb a constant positive reading by a marking.
The two readings are still positive even when one entry loses a unit. -/
theorem positive_iff (E : T → T → Prop) :
    Balanced E ↔ ∀ a b : T → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      Paired E a b → ∑ i, a i = ∑ i, b i := by
  constructor
  · exact fun h _ _ _ _ test => totals h test
  · intro h s hs
    have pos (i : T) : 0 < 2 + s i := by
      rcases hs.1 i with e|e|e <;> linarith
    have same : Paired E (fun _ => 2) (fun i => 2 + s i) := by
      intro i j e
      dsimp only
      linarith [hs.2 i j e]
    have eq := h _ _ (fun _ => by norm_num) pos same
    rw [sum_add_distrib] at eq
    linarith

theorem universal_iff (E : T → T → Prop) :
    Balanced E ↔ ∀ a b : T → ℝ, Paired E a b → ∑ i, a i = ∑ i, b i :=
  ⟨fun h _ _ => totals h, fun h => (positive_iff E).mpr (fun a b _ _ => h a b)⟩

/-- A pairing permutation suffices. It may revisit the same entry as
the second member of one test and the first member of another. -/
theorem by_permutation (σ : Equiv.Perm T) (h : ∀ i, E i (σ i)) : Balanced E := by
  intro s m
  have z : ∑ i, (s i + s (σ i)) = 0 :=
    sum_eq_zero (fun i _ => m.2 i _ (h i))
  rw [sum_add_distrib, Equiv.sum_comp] at z
  linarith

/-- Once totals are certified, any two exhaustive partitions may be used.
No contribution is counted twice within either reading. -/
theorem regroup {L U : Type} [Fintype L] [Fintype U] [DecidableEq L] [DecidableEq U]
    (p : T → L) (q : T → U) (b : Balanced E) (h : Paired E f g) :
    ∑ a, block p f a = ∑ u, block q g u := by
  unfold block
  rw [sum_fiberwise, sum_fiberwise]
  exact totals b h

/-- P4 for equivalent peers. P minus productive retention and the full
enclosing reading are calibrated separately for their own units. -/
theorem from_pairs {L U : Type} [Fintype L] [Fintype U] [Nonempty L]
    [DecidableEq L] [DecidableEq U]
    (p : T → L) (q : T → U) (dP dR out bg scale : ℝ)
    (lo : ∀ a, block p f a = asymmetry dP dR)
    (up : ∀ u, block q g u = (out + bg) * scale)
    (b : Balanced E) (h : Paired E f g) :
    RecurrenceLaw (asymmetry dP dR) out bg scale (Fintype.card U) (Fintype.card L) := by
  apply (weighted_iff Fintype.card_pos).mpr
  have eq := regroup p q b h
  simp_rw [lo, up] at eq
  rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at eq
  exact (mul_comm _ _).trans (eq.trans (mul_comm _ _))

/-- A test with one local entry per local unit and one enclosing group.
The actual positive scale is set by the upper reading alone. This
special arrangement already detects every failure of the pair criterion. -/
theorem representative_iff [Nonempty T] (E : T → T → Prop) :
    Balanced E ↔ ∀ g : T → ℝ, (∀ i, 0 < g i) → Paired E (fun _ => 2) g →
      RecurrenceLaw 2 1 1 ((∑ i, g i)/2) 1 (Fintype.card T) := by
  constructor
  · intro b g _ tests
    rw [weighted_iff Fintype.card_pos]
    have eq := totals b tests
    rw [sum_const, card_univ, nsmul_eq_mul] at eq
    push_cast
    linarith
  · intro h s hs
    have pos (i : T) : 0 < 2 + s i := by
      rcases hs.1 i with e|e|e <;> linarith
    have same : Paired E (fun _ => 2) (fun i => 2 + s i) := by
      intro i j e
      dsimp only
      linarith [hs.2 i j e]
    have eq := (weighted_iff Fintype.card_pos).mp (h _ pos same)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at eq
    push_cast at eq
    linarith

/-! A count-based source of the calibration for each tested pair.
The independent ratio in each domain is a log of a count ratio.
A reclassification pairs cross products on that pair only. -/

omit [Fintype T] in
theorem paired_by_counts (A B C D : T → Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] [∀ i, Nonempty (C i)] [∀ i, Nonempty (D i)]
    (lo : ∀ i, f i = Real.log ((Fintype.card (A i) : ℝ) / Fintype.card (B i)))
    (up : ∀ i, g i = Real.log ((Fintype.card (C i) : ℝ) / Fintype.card (D i)))
    (link : ∀ i j, E i j → Nonempty
      (((A i × A j) × (D i × D j) × Unit) ≃ ((C i × C j) × (B i × B j) × Unit))) :
    Paired E f g := by
  intro i j edge
  obtain ⟨e⟩ := link i j edge
  have eq := finite_exchange e
  have pos (X : Type) [Fintype X] [Nonempty X] : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.card_unit, Nat.cast_one,
    sub_self] at eq
  rw [lo, lo, up, up, Real.log_div (pos (A i)).ne' (pos (B i)).ne',
    Real.log_div (pos (A j)).ne' (pos (B j)).ne',
    Real.log_div (pos (C i)).ne' (pos (D i)).ne',
    Real.log_div (pos (C j)).ne' (pos (D j)).ne']
  rw [Real.log_div (mul_pos (pos (A i)) (pos (A j))).ne'
      (mul_pos (pos (B i)) (pos (B j))).ne',
    Real.log_div (mul_pos (pos (C i)) (pos (C j))).ne'
      (mul_pos (pos (D i)) (pos (D j))).ne',
    Real.log_mul (pos (A i)).ne' (pos (A j)).ne',
    Real.log_mul (pos (B i)).ne' (pos (B j)).ne',
    Real.log_mul (pos (C i)).ne' (pos (C j)).ne',
    Real.log_mul (pos (D i)).ne' (pos (D j)).ne'] at eq
  linarith


/-! Two small enclosures. -/

def chain (i j : Fin 3) := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

def reading (i : Fin 3) : ℝ := if i = 1 then 3 else 1

/-- The chain 0–1–2 covers all entries. On both edges the sum is four.
The complete totals are six and five. -/
theorem three_entries :
    Paired chain (fun _ => 2) reading ∧
    (∀ i, 0 < reading i) ∧ (∑ i, reading i) = 5 ∧
    ¬ RecurrenceLaw 2 1 1 ((∑ i, reading i)/2) 1 3 ∧ ¬ Balanced chain := by
  have paired : Paired chain (fun _ => 2) reading := by
    intro i j e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [reading, show (2 : Fin 3) ≠ 1 by decide]
  have pos (i : Fin 3) : 0 < reading i := by
    unfold reading
    split <;> norm_num
  have total : (∑ i, reading i) = 5 := by
    norm_num [Fin.sum_univ_succ, reading, show (2 : Fin 3) ≠ 1 by decide]
  have fail : ¬ RecurrenceLaw 2 1 1 ((∑ i, reading i)/2) 1 3 := by
    rw [total]
    norm_num [RecurrenceLaw]
  refine ⟨paired, pos, total, fail, fun b => fail ?_⟩
  simpa using (representative_iff chain).mp b reading pos paired

/-- Two equally sized classes. Each pair includes a distinguished entry
of at least one class. There is no disjoint pairing of all six entries. -/
abbrev SixEntries := Bool × Fin 3

def comparisons (i j : SixEntries) : Prop :=
  i.1 ≠ j.1 ∧ (i.2 = 0 ∨ j.2 = 0)

theorem no_permutation : ¬ ∃ σ : Equiv.Perm SixEntries, ∀ i, comparisons i (σ i) := by
  rintro ⟨σ,h⟩
  have one : σ (false, 1) = (true, 0) := by
    have a := h (false,1)
    generalize σ (false,1) = v at *
    revert a
    revert v
    unfold comparisons
    decide
  have two : σ (false, 2) = (true, 0) := by
    have a := h (false,2)
    generalize σ (false,2) = v at *
    revert a
    revert v
    unfold comparisons
    decide
  exact (by decide : (false, (1 : Fin 3)) ≠ (false, 2)) (σ.injective (one.trans two.symm))

theorem balanced_six : Balanced comparisons := by
  intro s m
  have pairs (i : Fin 3) : s (false,i) + s (true,i) = 0 := by
    have a := m.2 (false,i) (true,0) ⟨by simp, Or.inr rfl⟩
    have b := m.2 (false,0) (true,i) ⟨by simp, Or.inl rfl⟩
    have c := m.2 (false,0) (true,0) ⟨by simp, Or.inl rfl⟩
    linarith
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← sum_add_distrib]
  exact sum_eq_zero (fun i _ => pairs i)

def upper (i : SixEntries) : ℝ := if i.1 then 3 else 1

/-- None of the elementary readings agree. Six local comparisons and
three enclosing occurrences recover the same total. The net local
reading is 3−1 and the enclosing reading per occurrence is (1+1)·2. -/
theorem six_entries :
    Paired comparisons (fun _ => 2) upper ∧ (∀ i, upper i ≠ 2) ∧
    RecurrenceLaw (asymmetry 3 1) 1 1 2 3 6 := by
  have tests : Paired comparisons (fun _ => 2) upper := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨h,_⟩
    cases a <;> cases b <;> norm_num [upper] at *
  have different (i : SixEntries) : upper i ≠ 2 := by
    unfold upper
    split <;> norm_num
  have lo (a : SixEntries) : block id (fun _ => 2) a = asymmetry 3 1 := by
    simp only [block, sum_filter, id_eq]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    norm_num [asymmetry]
  have up (j : Fin 3) : block Prod.snd upper j = (1 + 1) * 2 := by
    norm_num [block, sum_filter, upper, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨tests, different, ?_⟩
  simpa [SixEntries] using from_pairs id Prod.snd 3 1 1 1 2 lo up balanced_six tests

end R2D.PartI.RecurrenceClosure
