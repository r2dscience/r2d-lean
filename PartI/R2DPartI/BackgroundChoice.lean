import R2DPartI.Background
import R2DPartI.Boundary

/-!
# Testing a minimum background count for P5

Fix the complete finite set of records and the local classification on
each side. Consider a proposed extra rule. Choose as few background labels
as possible while the local label and background label together distinguish
every record. Labels may be reused across distinct local classes. The two
sides minimize separately. No constraint aligns the two background maps.

The minimum is a cardinality. This rule does not select a unique partition
or imply that a least partition exists in the refinement order. It tests a
possible definition of background and makes no physical identification.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace R2D.PartI.BackgroundChoice
open Realization

variable {X H L : Type}

/-- One background label per record, with no collisions inside any local class. -/
def Fits (p : X → H) (m : ℕ) : Prop :=
  ∃ b : X → Fin m, Function.Injective (fun x => (p x, b x))

def Minimum (p : X → H) (m : ℕ) : Prop :=
  Fits p m ∧ ∀ n, Fits p n → m ≤ n

private theorem on_fiber {m : ℕ} {p : X → H} {b : X → Fin m}
    (joint : Function.Injective (fun x => (p x, b x))) (i : H) :
    Function.Injective (fun x : {x // p x = i} => b x.val) := by
  intro x y h
  exact Subtype.ext (joint (Prod.ext (x.property.trans y.property.symm) h))

section Cardinality

variable [Fintype X]

/-- Necessity follows by restriction. Conversely, independent embeddings of
the fibers can use the very same set of background labels. -/
theorem fits_iff (p : X → H) (m : ℕ) :
    Fits p m ↔ ∀ i, fiberCount p i ≤ m := by
  constructor
  · rintro ⟨b, joint⟩ i
    simpa only [fiberCount, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (on_fiber joint i)
  · intro h
    let g (i : H) : {x // p x = i} ↪ Fin m :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin]
        exact h i))
    let code : (Σ i, {x // p x = i}) → H × Fin m := fun t => (t.1, g t.1 t.2)
    have hc : Function.Injective code := by
      rintro ⟨i, u⟩ ⟨j, v⟩ he
      have hij : i = j := congrArg Prod.fst he
      subst j
      have huv : u = v := (g i).injective (congrArg Prod.snd he)
      subst v
      rfl
    refine ⟨fun x => g (p x) ⟨x, rfl⟩, ?_⟩
    intro x y he
    let slot (a : X) : Σ i, {x // p x = i} := ⟨p a, ⟨a, rfl⟩⟩
    have e : slot x = slot y := hc he
    exact congrArg (fun t : Σ i, {x // p x = i} => t.2.val) e

variable [Fintype H] [Fintype L]

/-- Largest local class, or zero when there are no local labels. -/
def capacity (p : X → H) := Finset.univ.sup (fiberCount p)

theorem fits_iff_capacity (p : X → H) (m : ℕ) :
    Fits p m ↔ capacity p ≤ m := by
  rw [fits_iff, capacity, Finset.sup_le_iff]
  simp

theorem minimum_capacity (p : X → H) : Minimum p (capacity p) :=
  ⟨(fits_iff_capacity p _).mpr le_rfl, fun n => (fits_iff_capacity p n).mp⟩

theorem minimum_iff (p : X → H) (m : ℕ) : Minimum p m ↔ m = capacity p := by
  constructor
  · exact fun h => le_antisymm (h.2 _ (minimum_capacity p).1) ((minimum_capacity p).2 _ h.1)
  · rintro rfl
    exact minimum_capacity p

/-- Any minimizing presentation actually uses every background label. -/
theorem uses_all [Nonempty H] {p : X → H} {m : ℕ} (hm : Minimum p m)
    {b : X → Fin m} (joint : Function.Injective (fun x => (p x, b x))) :
    Function.Surjective b := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fiberCount p)
  have e : fiberCount p i = m := hi.symm.trans ((minimum_iff p m).mp hm).symm
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨on_fiber joint i, by rw [Fintype.card_fin]; exact e⟩
  intro j
  obtain ⟨x, hx⟩ := bij.2 j
  exact ⟨x.val, hx⟩

variable [Nonempty X]

theorem capacity_pos (p : X → H) : 0 < capacity p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : 0 < fiberCount p (p x) := Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩
  exact h.trans_le ((fits_iff p _).mp (minimum_capacity p).1 (p x))

/-- Fraction of possible pairs used by a minimum presentation. -/
def packing (p : X → H) : ℝ :=
  Background.load (Fintype.card X) (Fintype.card H) (capacity p)

variable [Nonempty H] [Nonempty L]

/-- For two minimum presentations of the very same records, P5 is
equivalent to agreement of the fractions of available pairs used. -/
theorem law_iff (p : X → H) (q : X → L) {m n : ℕ}
    (hm : Minimum p m) (hn : Minimum q n) :
    SecondLaw (Real.log ((n : ℝ) / m)) ((Fintype.card L : ℝ) / Fintype.card H) ↔
      packing p = packing q := by
  rw [(minimum_iff p m).mp hm, (minimum_iff q n).mp hn]
  exact Background.equal_load_iff (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast capacity_pos p) (by exact_mod_cast capacity_pos q)

theorem packing_of_regular (p : X → H) {r : ℕ} (h : ∀ i, fiberCount p i = r) :
    packing p = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fiberCount p)
  have size : Fintype.card X = Fintype.card H * capacity p := by
    rw [partition_count p, show capacity p = r from hi.trans (h i)]
    simp [h]
  have hp := capacity_pos p
  unfold packing Background.load
  rw [size, Nat.cast_mul]
  exact div_self (by positivity)

/-- Constant fiber size on each side suffices. The two sizes may differ. -/
theorem law_of_regular (p : X → H) (q : X → L) {m n r s : ℕ}
    (hm : Minimum p m) (hn : Minimum q n)
    (hp : ∀ i, fiberCount p i = r) (hq : ∀ j, fiberCount q j = s) :
    SecondLaw (Real.log ((n : ℝ) / m)) ((Fintype.card L : ℝ) / Fintype.card H) := by
  rw [law_iff p q hm hn, packing_of_regular p hp, packing_of_regular q hq]

namespace Eight

/-- The same eight records are read in four high classes of sizes 1, 1, 2, 4
and in one low class of size 8. -/
def high (x : Fin 8) : Fin 4 :=
  if x.val < 1 then 0 else if x.val < 2 then 1 else if x.val < 4 then 2 else 3

def low (_ : Fin 8) : Fin 1 := 0

theorem no_empty_classes : Function.Surjective high ∧ Function.Surjective low := by
  unfold Function.Surjective
  decide

private theorem filter_count {Y Z : Type} [Fintype Y] [DecidableEq Z] (f : Y → Z) (i : Z) :
    fiberCount f i = (Finset.univ.filter (fun x => f x = i)).card := by
  unfold fiberCount
  refine Eq.trans ?_ (Fintype.card_subtype (fun x => f x = i))
  congr 1
  exact Subsingleton.elim _ _

theorem counts :
    fiberCount high 0 = 1 ∧ fiberCount high 1 = 1 ∧ fiberCount high 2 = 2 ∧
    fiberCount high 3 = 4 ∧ fiberCount low 0 = 8 := by
  simp only [filter_count]
  decide

theorem minima : Minimum high 4 ∧ Minimum low 8 := by
  have hh : Fits high 4 := by
    rw [fits_iff]
    simp only [filter_count]
    decide
  have hl : Fits low 8 := by
    rw [fits_iff]
    simp only [filter_count]
    decide
  obtain ⟨_, _, _, h, l⟩ := counts
  exact ⟨⟨hh, fun m hm => h ▸ (fits_iff high m).mp hm 3⟩,
    ⟨hl, fun n hn => l ▸ (fits_iff low n).mp hn 0⟩⟩

theorem unequal_packing : packing high = 1 / 2 ∧ packing low = 1 := by
  unfold packing Background.load
  rw [← (minimum_iff high 4).mp minima.1, ← (minimum_iff low 8).mp minima.2]
  norm_num

/-- Even at P3's numerical ratio for i = k = 1, every minimum choice
gives a factor of two for the background. P5 would require four. -/
theorem minimum_does_not_force_P5 {m n : ℕ} (hm : Minimum high m) (hn : Minimum low n) :
    FiniteEfficiency ((Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 4)) 1 1 ∧
    (n : ℝ) / m = 2 ∧
    ¬ SecondLaw (Real.log ((n : ℝ) / m))
      ((Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 4)) := by
  refine ⟨by norm_num [FiniteEfficiency, factor], ?_, ?_⟩
  · rw [(minimum_iff high m).mp hm, (minimum_iff low n).mp hn,
      ← (minimum_iff high 4).mp minima.1, ← (minimum_iff low 8).mp minima.2]
    norm_num
  · rw [law_iff high low hm hn, unequal_packing.1, unequal_packing.2]
    norm_num

end Eight

end Cardinality

/-! ## A least partition is a stronger requirement

Here a background must merge every pair that any sufficient background
could merge, even when the other background has a different label type.
This tests the literal refinement order on all sufficient partitions.
-/

/-- A background coarser than every sufficient background. -/
def Coarsest {B : Type} (p : X → H) (b : X → B) : Prop :=
  Function.Injective (fun x => (p x, b x)) ∧
  ∀ (D : Type) (c : X → D), Function.Injective (fun x => (p x, c x)) →
    ∀ x y, c x = c y → b x = b y

private theorem merge_foreign {B : Type} {p : X → H} {b : X → B}
    (hb : Coarsest p b) (x z : X) (h : p x ≠ p z) : b x = b z := by
  let c (t : X) := if t = z then x else t
  have hx : x ≠ z := fun e => h (congrArg p e)
  apply hb.2 X c _ x z
  · simp [c, hx]
  · intro u v he
    have e : p u = p v := congrArg Prod.fst he
    have f : c u = c v := congrArg Prod.snd he
    by_cases hu : u = z <;> by_cases hv : v = z
    · exact hu.trans hv.symm
    · simp [c, hu, hv] at f
      exact (h (by rw [f, ← e, hu])).elim
    · simp [c, hu, hv] at f
      exact (h (by rw [← f, e, hv])).elim
    · simpa [c, hu, hv] using f

/-- A nontrivial local class and an outside record obstruct a least
complement. Each of two same-class records can separately be identified
with the outside record, but identifying both destroys sufficiency. -/
theorem coarsest_iff (p : X → H) :
    (∃ (B : Type) (b : X → B), Coarsest p b) ↔
    Function.Injective p ∨ ∀ x y, p x = p y := by
  constructor
  · rintro ⟨B, b, hb⟩
    by_cases h : ∀ x y, p x = p y
    · exact Or.inr h
    left
    intro x y e
    have hz : ∃ z, p x ≠ p z := by
      by_contra! hn
      exact h (fun a d => (hn a).symm.trans (hn d))
    obtain ⟨z, hz⟩ := hz
    exact hb.1 (Prod.ext e ((merge_foreign hb x z hz).trans
      (merge_foreign hb y z (e ▸ hz)).symm))
  · rintro (inj | const)
    · exact ⟨Unit, fun _ => (), fun _ _ h => inj (congrArg Prod.fst h),
        fun _ _ _ _ _ _ => rfl⟩
    · exact ⟨X, id, fun _ _ h => congrArg Prod.snd h,
        fun _ _ hc x y e => hc (Prod.ext (const x y) e)⟩

theorem coarsest_minimum {B : Type} [Fintype B] {p : X → H} {b : X → B}
    (hb : Coarsest p b) (onto : Function.Surjective b) :
    Minimum p (Fintype.card B) := by
  constructor
  · refine ⟨fun x => Fintype.equivFin B (b x), ?_⟩
    intro x y he
    have e : p x = p y := congrArg Prod.fst he
    have f : Fintype.equivFin B (b x) = Fintype.equivFin B (b y) := congrArg Prod.snd he
    exact hb.1 (Prod.ext e ((Fintype.equivFin B).injective f))
  · rintro n ⟨c, hc⟩
    let pick (i : B) := Classical.choose (onto i)
    have right (i : B) : b (pick i) = i := Classical.choose_spec (onto i)
    have hj : Function.Injective (fun i => c (pick i)) := by
      intro i j e
      exact (right i).symm.trans ((hb.2 _ c hc _ _ e).trans (right j))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hj

theorem coarsest_regular [Fintype X] {B : Type} {p : X → H} {b : X → B}
    (hb : Coarsest p b) (onto : Function.Surjective p) :
    ∃ r, ∀ i, fiberCount p i = r := by
  rcases (coarsest_iff p).mp ⟨B, b, hb⟩ with inj | const
  · refine ⟨1, fun i => ?_⟩
    obtain ⟨x, hx⟩ := onto i
    haveI : Unique {x // p x = i} :=
      ⟨⟨⟨x, hx⟩⟩, fun y => Subtype.ext (inj (y.property.trans hx.symm))⟩
    exact Fintype.card_unique
  · refine ⟨Fintype.card X, fun i => ?_⟩
    obtain ⟨x, hx⟩ := onto i
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun y => (const y x).trans hx))

/-- When all four projections use their entire declared label sets,
least complements on both sides force P5 in the restricted cases above. -/
theorem law_of_coarsest [Fintype X] [Fintype H] [Fintype L]
    [Nonempty X] [Nonempty H] [Nonempty L] {B A : Type} [Fintype B] [Fintype A]
    {p : X → H} {q : X → L} {b : X → B} {a : X → A}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hb : Function.Surjective b) (ha : Function.Surjective a)
    (before : Coarsest p b) (after : Coarsest q a) :
    SecondLaw (Real.log ((Fintype.card A : ℝ) / Fintype.card B))
      ((Fintype.card L : ℝ) / Fintype.card H) := by
  obtain ⟨_, high⟩ := coarsest_regular before hp
  obtain ⟨_, low⟩ := coarsest_regular after hq
  exact law_of_regular p q (coarsest_minimum before hb) (coarsest_minimum after ha) high low

end R2D.PartI.BackgroundChoice
