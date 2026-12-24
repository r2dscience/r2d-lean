import R2D200
import Mathlib.Data.ZMod.Basic

/-! R²D Addendum 202. Five groups of finite counting theorems.
The native receiving-count limit is inherited as a hypothesis; the identification
of the physical horizon's native domain is not asserted by this formalization. -/

open Filter Topology
open scoped BigOperators
namespace R2D202

/-! 202.1: Shared background symmetry need not preserve completion counts. -/

def PairDomain {G : Type*} [AddGroup G] (D : Finset G) :=
  {p : G × G // p.2 - p.1 ∈ D}

noncomputable def pairEquiv {G : Type*} [AddCommGroup G] (D : Finset G) :
    PairDomain D ≃ G × {d : G // d ∈ D} where
  toFun p := (p.val.1, ⟨p.val.2 - p.val.1, p.property⟩)
  invFun p := ⟨(p.1, p.1 + p.2.val), by
    show p.1 + p.2.val - p.1 ∈ D
    simp [add_comm p.1 p.2.val, p.2.property]⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨u,v⟩, h⟩
    simp
  right_inv p := by
    rcases p with ⟨u, ⟨d, hd⟩⟩
    simp [add_comm u d]

theorem pair_count {G : Type*} [AddCommGroup G] [Fintype G] (D : Finset G) :
    Nat.card (PairDomain D) = Fintype.card G * D.card := by
  rw [Nat.card_congr (pairEquiv D), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_coe]

noncomputable def marginalEquiv {G : Type*} [AddCommGroup G] (D : Finset G) (u : G) :
    {v : G // v-u ∈ D} ≃ {d : G // d ∈ D} where
  toFun v := ⟨v.val-u, v.property⟩
  invFun d := ⟨d.val+u, by simp [d.property]⟩
  left_inv v := by apply Subtype.ext; simp
  right_inv d := by apply Subtype.ext; simp

theorem left_marginal_count {G : Type*} [AddCommGroup G] (D : Finset G) (u : G) :
    Nat.card {v : G // v-u ∈ D} = D.card := by
  rw [Nat.card_congr (marginalEquiv D u), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem pair_translation {G : Type*} [AddCommGroup G] (D : Finset G) (u v t : G) :
    v + t - (u + t) ∈ D ↔ v - u ∈ D := by
  rw [add_sub_add_right_eq_sub]

theorem pair_reversal {G : Type*} [AddCommGroup G] (D : Finset G)
    (h : ∀ d ∈ D, -d ∈ D) (u v : G) :
    u-v ∈ D ↔ v-u ∈ D := by
  constructor <;> intro hd
  · simpa [neg_sub] using h _ hd
  · simpa [neg_sub] using h _ hd

theorem diagonal_common {G : Type*} [AddCommGroup G] (D : Finset G)
    (h : 0 ∈ D) (u : G) : u-u ∈ D := by simpa

theorem right_marginal_count {G : Type*} [AddCommGroup G] (D : Finset G)
    (h : ∀ d ∈ D, -d ∈ D) (v : G) :
    Nat.card {u : G // v-u ∈ D} = D.card := by
  let e : {u : G // v-u ∈ D} ≃ {u : G // u-v ∈ D} :=
    Equiv.subtypeEquivRight (fun u => (pair_reversal D h u v).symm)
  rw [Nat.card_congr e, left_marginal_count]

def D0 : Finset (ZMod 6) := {0,1,5}
def D1 : Finset (ZMod 6) := {0,3}

/-- Theorem 202.1: explicit symmetric, common-reference continuations with
    distinct cardinalities (18 versus 12), both admitting every diagonal mark. -/
theorem common_background_not_neutral :
    (0 ∈ D0 ∧ 0 ∈ D1) ∧
    (∀ d ∈ D0, -d ∈ D0) ∧ (∀ d ∈ D1, -d ∈ D1) ∧
    Nat.card (PairDomain D0) = 18 ∧ Nat.card (PairDomain D1) = 12 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [pair_count, ZMod.card]
    decide
  · rw [pair_count, ZMod.card]
    decide

theorem excess_log_exact (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log ((a*c)/(b*d)) = Real.log (a/b) + Real.log (c/d) := by
  rw [show (a*c)/(b*d) = (a/b)*(c/d) by field_simp,
    Real.log_mul (div_ne_zero ha.ne' hb.ne') (div_ne_zero hc.ne' hd.ne')]

/-! 202.2: Quantitative suppression of count defects in a sum of comparisons. -/

theorem defect_log_bound (a b L K : ℝ)
    (hL : 0 < L) (ha : L ≤ a) (hb : L ≤ b)
    (hK : |a-b| ≤ K) : |Real.log (a/b)| ≤ K/L := by
  have ha' := hL.trans_le ha
  have hb' := hL.trans_le hb
  have hK' := (abs_nonneg _).trans hK
  have upper (x y : ℝ) (hx : 0 < x) (hy : L ≤ y)
      (hxy : x-y ≤ K) : Real.log (x/y) ≤ K/L := by
    have hy' := hL.trans_le hy
    calc
      Real.log (x/y) ≤ x/y-1 := Real.log_le_sub_one_of_pos (div_pos hx hy')
      _ = (x-y)/y := by field_simp
      _ ≤ K/y := div_le_div_of_nonneg_right hxy hy'.le
      _ ≤ K/L := div_le_div_of_nonneg_left hK' hL hy
  have h1 := upper a b ha' hb (le_trans (le_abs_self _) hK)
  have h2 := upper b a hb' ha (by linarith [neg_abs_le (a-b)])
  -- The lower bound follows from reversing the exact log ratio.
  rw [show b/a = (a/b)⁻¹ by field_simp] at h2
  rw [Real.log_inv] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

noncomputable def excess (N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.log (a j/b j)

theorem excess_bound (N : ℕ) (a b : ℕ → ℝ) (L K : ℝ)
    (hL : 0 < L) (ha : ∀ j < N, L ≤ a j) (hb : ∀ j < N, L ≤ b j)
    (hK : ∀ j < N, |a j-b j| ≤ K) :
    |excess N a b| ≤ (N:ℝ)*(K/L) := by
  unfold excess
  calc
    _ ≤ ∑ j ∈ Finset.range N, |Real.log (a j/b j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, K/L := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact defect_log_bound _ _ _ _ hL (ha j hj') (hb j hj') (hK j hj')
    _ = _ := by simp

/-- Theorem 202.2: if N/m has a finite limit and m K/L tends to zero,
    the accumulated absolute count defect tends to zero. -/
theorem asymptotic_neutrality (N : ℕ → ℕ) (a b : ℕ → ℕ → ℝ)
    (L K : ℕ → ℝ) (P : ℝ)
    (hL : ∀ m, 0 < L m)
    (ha : ∀ m j, j < N m → L m ≤ a m j)
    (hb : ∀ m j, j < N m → L m ≤ b m j)
    (hK : ∀ m j, j < N m → |a m j-b m j| ≤ K m)
    (hN : Tendsto (fun m : ℕ => (N m:ℝ)/m) atTop (𝓝 P))
    (hsmall : Tendsto (fun m : ℕ => (m:ℝ)*K m/L m) atTop (𝓝 0)) :
    Tendsto (fun m => excess (N m) (a m) (b m)) atTop (𝓝 0) := by
  have h := hN.mul hsmall
  rw [mul_zero] at h
  have hbound : Tendsto (fun m => (N m:ℝ)*(K m/L m)) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm', (hL m).ne']
    ring
  apply squeeze_zero_norm' _ hbound
  filter_upwards [] with m
  simpa [Real.norm_eq_abs] using
    excess_bound (N m) (a m) (b m) (L m) (K m) (hL m)
      (ha m) (hb m) (hK m)

/-! 202.3: Reclassification counts classes, not sizes of fibers. -/

noncomputable def receivingEquiv {C X : Type*} (r : C → X)
    (hr : Function.Surjective r) : Quotient (Setoid.ker r) ≃ X := by
  let f : Quotient (Setoid.ker r) → X := Quotient.lift r (fun _ _ h => h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    exact Quotient.sound (show Setoid.ker r |>.r x y from hxy)
  · intro x
    obtain ⟨c,hc⟩ := hr x
    exact ⟨Quotient.mk _ c, hc⟩

/-- Theorem 202.3. Unequal fiber sizes do not affect the receiving cardinality. -/
theorem reclassification_count {C X : Type*} [Finite X] (r : C → X)
    (hr : Function.Surjective r) :
    Nat.card (Quotient (Setoid.ker r)) = Nat.card X :=
  Nat.card_congr (receivingEquiv r hr)

/-! 202.4: One common continuation for the entire joint native domain suffices. -/

def Complete {X B : Type*} (C : X → B → Prop) := {p : X × B // C p.1 p.2}
def receive {X B : Type*} {C : X → B → Prop} (p : Complete C) : X := p.val.1

theorem common_section_surjective {X B : Type*} (C : X → B → Prop)
    (b : B) (h : ∀ x, C x b) : Function.Surjective (@receive X B C) := by
  intro x
  exact ⟨⟨(x,b), h x⟩, rfl⟩

/-- Theorem 202.4. The extension domain can be arbitrarily correlated;
    the hypothesis concerns one common section over the full joint X. -/
theorem common_section_count {X B : Type*} [Finite X] (C : X → B → Prop)
    (b : B) (h : ∀ x, C x b) :
    Nat.card (Quotient (Setoid.ker (@receive X B C))) = Nat.card X :=
  reclassification_count _ (common_section_surjective C b h)

-- Actual finite joint assignment domains for Addendum 200.
abbrev Plus (a b n total : ℕ) :=
  (Fin n → Fin a) × (Fin (total-n) → Fin b)
abbrev Ref (b total : ℕ) := Fin total → Fin b

theorem plus_card (a b n total : ℕ) :
    Nat.card (Plus a b n total) = R2D200.ownerPlus a b n total := by
  simp [Plus, R2D200.ownerPlus, Nat.card_eq_fintype_card]
theorem ref_card (b total : ℕ) :
    Nat.card (Ref b total) = R2D200.ownerRef b total := by
  simp [Ref, R2D200.ownerRef, Nat.card_eq_fintype_card]

/-! 202.5: Native owner log comparison after reclassification. -/

theorem receiving_log_exact {B : Type*} (m n total : ℕ)
    (hm : 0 < m) (hn : n ≤ total)
    (C : Plus (Nat.choose (2*m) m) (Nat.choose (2*m) (m+1)) n total → B → Prop)
    (D : Ref (Nat.choose (2*m) (m+1)) total → B → Prop)
    (b : B) (hC : ∀ x, C x b) (hD : ∀ x, D x b) :
    Real.log ((Nat.card (Quotient (Setoid.ker (@receive _ B C))) : ℝ) /
        (Nat.card (Quotient (Setoid.ker (@receive _ B D))) : ℝ)) =
      R2D200.nativeLog m n := by
  rw [common_section_count C b hC, common_section_count D b hD, plus_card, ref_card]
  exact R2D200.native_product m n total hm hn

/-- Theorem 202.5. The exact logarithmic receiving comparison inherits the
    normalized native receiving-label limit from Addenda 198–200. -/
theorem receiving_log_limit (N T : ℕ → ℕ) (P : ℝ)
    (B : ℕ → Type) (b : ∀ m, B m)
    (C : ∀ m, Plus (Nat.choose (2*m) m) (Nat.choose (2*m) (m+1)) (N m) (T m) → B m → Prop)
    (D : ∀ m, Ref (Nat.choose (2*m) (m+1)) (T m) → B m → Prop)
    (hC : ∀ m x, C m x (b m)) (hD : ∀ m x, D m x (b m))
    (hNT : ∀ m, N m ≤ T m)
    (hP : Tendsto (fun m : ℕ => (N m:ℝ)/m) atTop (𝓝 P)) :
    Tendsto (fun m => Real.log
      ((Nat.card (Quotient (Setoid.ker (@receive _ (B m) (C m)))) : ℝ) /
       (Nat.card (Quotient (Setoid.ker (@receive _ (B m) (D m)))) : ℝ)))
      atTop (𝓝 P) := by
  apply (R2D200.native_limit N P hP).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (receiving_log_exact m (N m) (T m) hm (hNT m) (C m) (D m)
    (b m) (hC m) (hD m)).symm

end R2D202
