import R2DPartI.BinaryLegs

/-!
# What the paired enclosure leaves undetermined

Both readings count each ordered realization once in one enclosure.
One records the first peer gaining a tail. The other records that
either peer gains a tail at the expense of the other. Only the latter
event is insensitive to interchanging the peers. It groups two fibers
of ordered realizations. It does not quotient out pairs of realizations.

We keep the center fixed and restrict the comparison to the two nearest
opposed classes. Other parts of the enclosure remain in the partition.
Choosing these comparison events and interpreting their counts as
actual directional occurrences are additional physical premises.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.PairedChoice
open Coins BinaryLegs Realization

abbrev Enclosure (i k : ℕ) :=
  {p : Micro (i+k) × Micro (i+k) // p.1.card + p.2.card = 2*k}

variable {i k : ℕ}

def level (p : Enclosure i k) := p.val.1.card

def exchange (p : Enclosure i k) : Enclosure i k :=
  ⟨p.val.swap, (Nat.add_comm _ _).trans p.property⟩

theorem involution (p : Enclosure i k) : exchange (exchange p) = p := rfl

theorem total (p : Enclosure i k) : level p + level (exchange p) = 2*k := p.property

def fiber (i k t : ℕ) : Finset (Enclosure i k) :=
  Finset.univ.filter (fun p => level p = t)

@[simp] theorem mem_fiber {p : Enclosure i k} {t : ℕ} :
    p ∈ fiber i k t ↔ level p = t := by simp [fiber]

/-- A complete fiber, without weights or repeated copies. -/
def split (i k t : ℕ) (ht : t ≤ 2*k) :
    {p : Enclosure i k // level p = t} ≃ Cell (i+k) t × Cell (i+k) (2*k-t) where
  toFun p := (⟨p.val.val.1,p.property⟩, ⟨p.val.val.2, by
    have h := p.val.property
    have g : p.val.val.1.card = t := p.property
    omega⟩)
  invFun q := ⟨⟨(q.1.val, q.2.val), by
    change q.1.val.card + q.2.val.card = 2*k
    rw [q.1.property, q.2.property, Nat.add_sub_of_le ht]⟩, q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fiber_count (i k t : ℕ) :
    (fiber i k t).card = slice (i+k) 1 (2*k) t := by
  by_cases ht : t ≤ 2*k
  · have h := Fintype.card_congr (split i k t ht)
    rw [Fintype.subtype_card, Fintype.card_prod, cell_count, cell_count] at h
    rw [fiber, h, slice, extension_eq_choose, if_pos ht, mul_one, W_eq_choose (i+k) (2*k-t)]
  · have empty : fiber i k t = ∅ := by
      ext p
      have h := total p
      rw [mem_fiber]; simp
      omega
    rw [empty, Finset.card_empty, slice, extension_eq_choose, if_neg ht, mul_zero]

theorem disjoint {a b : ℕ} (ne : a ≠ b) : Disjoint (fiber i k a) (fiber i k b) := by
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    ne ((mem_fiber.mp ha).symm.trans (mem_fiber.mp hb))

theorem cover (i k : ℕ) :
    (Finset.range (i+k+1)).biUnion (fiber i k) = Finset.univ := by
  ext p
  have h : level p ≤ i+k := card_finset_fin_le p.val.1
  exact iff_of_true (Finset.mem_biUnion.mpr
    ⟨level p, Finset.mem_range.mpr (Nat.lt_succ_of_le h), mem_fiber.mpr rfl⟩)
      (Finset.mem_univ p)

theorem exhaust (i k : ℕ) :
    Fintype.card (Enclosure i k) = compose (i+k) 2 (2*k) := by
  rw [← Finset.card_univ, ← cover, Finset.card_biUnion]
  · simp only [fiber_count, reconstruction]
  · exact fun _ _ _ _ h => disjoint h

def plus (i k : ℕ) := fiber i k (k+1)
def minus (i k : ℕ) := fiber i k (k-1)
def pooled (i k : ℕ) := plus i k ∪ minus i k

theorem exchange_plus (hk : 0 < k) (p : Enclosure i k) :
    exchange p ∈ plus i k ↔ p ∈ minus i k := by
  have h := total p
  simp only [plus, minus, mem_fiber]
  omega

theorem exchange_minus (hk : 0 < k) (p : Enclosure i k) :
    exchange p ∈ minus i k ↔ p ∈ plus i k :=
  (exchange_plus hk (exchange p)).symm

theorem apart (i k : ℕ) : Disjoint (plus i k) (minus i k) :=
  disjoint (by omega : k+1 ≠ k-1)

theorem counts (i : ℕ) (hk : 0 < k) :
    (fiber i k k).card = Fintype.card (Central i k) ∧
    (plus i k).card = Fintype.card (Opposed i k) ∧
    (minus i k).card = Fintype.card (Opposed i k) ∧
    (pooled i k).card = 2 * Fintype.card (Opposed i k) := by
  have eq : (minus i k).card = (plus i k).card := by
    exact Finset.card_bij' (fun p _ => exchange p) (fun p _ => exchange p)
      (fun p hp => (exchange_plus hk p).mpr hp)
      (fun p hp => (exchange_minus hk p).mpr hp)
      (fun p _ => involution p) (fun p _ => involution p)
  rw [pooled, Finset.card_union_of_disjoint (apart i k), eq, plus,
    fiber_count, fiber_count, (enclosing_counts i hk).1, (enclosing_counts i hk).2,
    two_mul]
  exact ⟨rfl,rfl,rfl,rfl⟩

def ratio (s : Finset (Enclosure i k)) : ℝ := (s.card : ℝ) / (fiber i k k).card

theorem ratios (hi : 0 < i) (hk : 0 < k) :
    FiniteEfficiency (ratio (plus i k)) i k ∧
    FiniteEfficiency (ratio (minus i k)) i k ∧
    ratio (pooled i k) = 2 * (factor i k * factor k i) ∧
    ¬ FiniteEfficiency (ratio (pooled i k)) i k := by
  obtain ⟨c,p,m,b⟩ := counts i hk
  have h := (factor_bounds hi hk).1
  simp only [ratio, FiniteEfficiency, c,p,m,b, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_assoc, pair_ratio hi hk]
  exact ⟨trivial,trivial,trivial,by linarith⟩

/-- Only the first peer's count may affect inclusion. -/
def Whole (s : Finset (Enclosure i k)) : Prop :=
  ∀ p ∈ s, ∀ q, level p = level q → q ∈ s

def Invariant (s : Finset (Enclosure i k)) : Prop :=
  ∀ p, exchange p ∈ s ↔ p ∈ s

theorem complete_events (i k : ℕ) :
    Whole (plus i k) ∧ Whole (minus i k) ∧ Whole (pooled i k) := by
  simp only [Whole, pooled, Finset.mem_union, plus, minus, mem_fiber]
  exact ⟨fun _ hp _ eq => eq.symm.trans hp, fun _ hp _ eq => eq.symm.trans hp,
    fun _ hp _ eq => eq ▸ hp⟩

theorem pooled_invariant (i : ℕ) (hk : 0 < k) : Invariant (pooled i k) := by
  intro p
  rw [pooled, Finset.mem_union, Finset.mem_union, exchange_plus hk, exchange_minus hk, or_comm]

/-- Even if partial fibers are allowed, no rule invariant under exchange
can select exactly one realization from each exchanged pair. -/
theorem no_invariant_selector (hi : 0 < i) (hk : 0 < k)
    (s : Finset (Enclosure i k)) (inv : Invariant s) :
    ¬ ∀ p ∈ pooled i k, (p ∈ s ↔ exchange p ∉ s) := by
  have pos : 0 < (plus i k).card := (counts i hk).2.1.symm ▸ opposed_pos hi hk
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  intro pick
  have h := pick p (Finset.mem_union.mpr (Or.inl hp))
  rw [inv p] at h
  exact iff_not_self h

/-- Restriction to the two adjacent classes matters here. There are
exactly three nonempty readings by whole fibers inside this band. -/
theorem choices {s : Finset (Enclosure i k)} (nonempty : s.Nonempty)
    (within : s ⊆ pooled i k) (whole : Whole s) :
    s = plus i k ∨ s = minus i k ∨ s = pooled i k := by
  have take (t : ℕ) (p : Enclosure i k) (hp : p ∈ s) (h : p ∈ fiber i k t) :
      fiber i k t ⊆ s := fun q hq => whole p hp q ((mem_fiber.mp h).trans (mem_fiber.mp hq).symm)
  obtain ⟨p,hp⟩ := nonempty
  rcases Finset.mem_union.mp (within hp) with a | b
  · have sub : plus i k ⊆ s := take _ p hp a
    by_cases h : ∃ q ∈ s, q ∈ minus i k
    · obtain ⟨q,hq,h⟩ := h
      exact Or.inr (Or.inr (Finset.Subset.antisymm within (Finset.union_subset sub (take _ q hq h))))
    · exact Or.inl (Finset.Subset.antisymm
        (fun q hq => (Finset.mem_union.mp (within hq)).resolve_right (fun h' => h ⟨q,hq,h'⟩)) sub)
  · have sub : minus i k ⊆ s := take _ p hp b
    by_cases h : ∃ q ∈ s, q ∈ plus i k
    · obtain ⟨q,hq,h⟩ := h
      exact Or.inr (Or.inr (Finset.Subset.antisymm within (Finset.union_subset (take _ q hq h) sub)))
    · exact Or.inr (Or.inl (Finset.Subset.antisymm
        (fun q hq => (Finset.mem_union.mp (within hq)).resolve_left (fun h' => h ⟨q,hq,h'⟩)) sub))

theorem ordered_not_invariant (hi : 0 < i) (hk : 0 < k) :
    ¬ Invariant (plus i k) ∧ ¬ Invariant (minus i k) := by
  have pos : 0 < (plus i k).card := (counts i hk).2.1.symm ▸ opposed_pos hi hk
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  have no := Finset.disjoint_left.mp (apart i k) hp
  exact ⟨fun inv => no ((exchange_plus hk p).mp ((inv p).mpr hp)),
    fun inv => no ((inv p).mp ((exchange_minus hk p).mpr hp))⟩

/-- A sharp classification with a fixed central denominator. Within
the stated family, exchange invariance forces pooling. An ordered
directional choice gives P3, whichever role is distinguished. -/
theorem classification (hi : 0 < i) (hk : 0 < k) {s : Finset (Enclosure i k)}
    (nonempty : s.Nonempty) (within : s ⊆ pooled i k) (whole : Whole s) :
    (Invariant s ↔ s = pooled i k) ∧
    (FiniteEfficiency (ratio s) i k ↔ ¬ Invariant s) := by
  obtain ⟨p,m,_,b⟩ := ratios hi hk
  obtain ⟨np,nm⟩ := ordered_not_invariant hi hk
  have inv := pooled_invariant i hk
  refine ⟨⟨fun h => ?_, fun h => h.symm ▸ inv⟩, ?_⟩
  · rcases choices nonempty within whole with rfl | rfl | rfl
    · exact False.elim (np h)
    · exact False.elim (nm h)
    · rfl
  · rcases choices nonempty within whole with rfl | rfl | rfl
    · exact iff_of_true p np
    · exact iff_of_true m nm
    · exact iff_of_false b (not_not.mpr inv)

/-- The pooled ratio here exceeds one. Reordering the two counts to
restore a ratio below one still does not give the ordered P3 value. -/
theorem five :
    (fiber 5 5 5).card = 63504 ∧ (plus 5 5).card = 44100 ∧
    (pooled 5 5).card = 88200 ∧ ratio (plus 5 5) = 25/36 ∧
    ratio (pooled 5 5) = 25/18 ∧ (ratio (pooled 5 5))⁻¹ = 18/25 ∧
    ¬ FiniteEfficiency (ratio (pooled 5 5))⁻¹ 5 5 := by
  obtain ⟨c,p,_,b⟩ := counts 5 (by decide : 0 < 5)
  norm_num [ratio,c,p,b,five_each.1,five_each.2.1,FiniteEfficiency,factor]

/-- A sign or orientation test alone cannot generally recover P3.
At 1,1 both readings already have positive loss. -/
theorem one :
    ratio (plus 1 1) = 1/4 ∧ ratio (pooled 1 1) = 1/2 ∧
    0 < -Real.log (ratio (plus 1 1)) ∧ 0 < -Real.log (ratio (pooled 1 1)) := by
  obtain ⟨p,_,b,_⟩ := ratios (by decide : 0 < 1) (by decide : 0 < 1)
  unfold FiniteEfficiency at p
  rw [p,b]
  norm_num [factor]
  constructor <;> exact Real.log_neg (by norm_num) (by norm_num)

/-- Sum the enclosing multiplicities of all classes taken in full.
Empty classes contribute zero. -/
def mass (s : Finset (Enclosure i k)) : ℕ :=
  ∑ t ∈ (Finset.range (i+k+1)).filter (fun t => fiber i k t ⊆ s),
    slice (i+k) 1 (2*k) t

/-- Counting once per pair agrees with the sum over the selected levels. -/
theorem regroup {s : Finset (Enclosure i k)} (whole : Whole s) :
    s.card = mass s := by
  let levels := (Finset.range (i+k+1)).filter (fun t => fiber i k t ⊆ s)
  have eq : levels.biUnion (fiber i k) = s := by
    ext p
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨_,ht,hp⟩
      exact (Finset.mem_filter.mp ht).2 hp
    · intro hp
      have h : level p ≤ i+k := card_finset_fin_le p.val.1
      refine ⟨level p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),?_⟩,
        mem_fiber.mpr rfl⟩
      exact fun q hq => whole p hp q (mem_fiber.mp hq).symm
  calc
    s.card = (levels.biUnion (fiber i k)).card := congrArg Finset.card eq.symm
    _ = ∑ t ∈ levels, (fiber i k t).card := Finset.card_biUnion (fun _ _ _ _ h => disjoint h)
    _ = mass s := by simp only [fiber_count, mass, levels]

/-- Under the one-occurrence-per-pair convention, exact P1 holds
for each positive regrouping relative to its own possible count.
This does not tell us which event a physical leg represents. -/
theorem exact_p1 {s : Finset (Enclosure i k)} (nonempty : s.Nonempty)
    (whole : Whole s) :
    0 < mass s ∧ 0 < slice (i+k) 1 (2*k) k ∧
    Proportional (Real.log (ratio s))
      (Real.log ((mass s : ℝ) / slice (i+k) 1 (2*k) k)) 0 := by
  have h : 0 < slice (i+k) 1 (2*k) k :=
    (slice_pos _ _ _ _).mpr ⟨by omega, by omega, by rw [mul_one]; omega⟩
  refine ⟨(regroup whole) ▸ Finset.card_pos.mpr nonempty, h, ?_⟩
  simp [Proportional, ratio, regroup whole, fiber_count]

end R2D.PartI.PairedChoice
