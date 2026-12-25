import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # One catalog with prescribed conditional counts at all shells

Keep the surrounding reference z and all visible marks except one.
The corresponding replacement count can vary by shell even when every
complete visible record has the same number of compatible references.
-/
namespace R2D210.Catalog
noncomputable section
set_option autoImplicit false

variable {I : Type*} {n : I → ℕ}

abbrev Record (n : I → ℕ) := (i : I) → ZMod (n i)
abbrev Profile (n : I → ℕ) := (i : I) → Finset (ZMod (n i))

def admits (S : Profile n) (w z : Record n) : Prop := ∀ i, w i - z i ∈ S i

/-- Select one allowed difference per shell. -/
def differences (S : Profile n) (w : Record n) :
    {z // admits S w z} ≃ ((i : I) → ↥(S i)) where
  toFun z i := ⟨w i - z.val i, z.property i⟩
  invFun b := ⟨fun i => w i - (b i).val, fun i => by
    rw [sub_sub_cancel]
    exact (b i).property⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact sub_sub_cancel (w i) (z.val i)
  right_inv b := by
    funext i
    apply Subtype.ext
    exact sub_sub_cancel (w i) (b i).val

theorem uniform [Fintype I] (S : Profile n) (w : Record n) :
    Nat.card {z // admits S w z} = ∏ i, (S i).card := by
  rw [Nat.card_congr (differences S w), Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem full (S : Profile n) (h : ∀ i, (S i).Nonempty) (w : Record n) :
    ∃ z, admits S w z := by
  let b : (i : I) → ↥(S i) := fun i => ⟨(h i).choose,(h i).choose_spec⟩
  exact ⟨_, ((differences S w).symm b).property⟩

/-- The total count factors into the visible count and the common
multiplicity of the hidden references. -/
def joint (S : Profile n) :
    (Σ w, {z // admits S w z}) ≃ (Record n × ((i : I) → ↥(S i))) where
  toFun e := (e.1,differences S e.1 e.2)
  invFun p := ⟨p.1,(differences S p.1).symm p.2⟩
  left_inv e := by simp
  right_inv p := by simp

theorem total [Fintype I] [∀ i, NeZero (n i)] (S : Profile n) :
    Nat.card (Σ w, {z // admits S w z}) = (∏ i, n i) * (∏ i, (S i).card) := by
  rw [Nat.card_congr (joint S),Nat.card_prod]
  unfold Record
  rw [Nat.card_pi,Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, ZMod.card]

/-- Cross multiplication of the two visible frequencies. This holds even
when the two catalogs have different numbers of reference records. -/
theorem same_distribution [Fintype I] [∀ i, NeZero (n i)]
    (S T : Profile n) (w : Record n) :
    Nat.card {z // admits S w z} * Nat.card (Σ u, {z // admits T u z}) =
      Nat.card {z // admits T w z} * Nat.card (Σ u, {z // admits S u z}) := by
  rw [uniform, uniform, total, total]
  ac_rfl

variable [DecidableEq I] {S : Profile n} {w z : Record n}

theorem update_iff (h : admits S w z) (i : I) (x : ZMod (n i)) :
    admits S (Function.update w i x) z ↔ x - z i ∈ S i := by
  constructor
  · intro a
    simpa only [Function.update_self] using a i
  · intro a j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact a
    · rw [Function.update_of_ne hj]
      exact h j

/-- A candidate replacement is identified with its difference from the
surrounding reference. -/
def replacements (h : admits S w z) (i : I) :
    {x // admits S (Function.update w i x) z} ≃ ↥(S i) where
  toFun x := ⟨x.val - z i, (update_iff h i _).mp x.property⟩
  invFun b := ⟨b.val + z i, (update_iff h i _).mpr (by
    rw [add_sub_cancel_right]
    exact b.property)⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv b := Subtype.ext (add_sub_cancel_right _ _)

theorem cut (h : admits S w z) (i : I) :
    Nat.card {x // admits S (Function.update w i x) z} = (S i).card := by
  rw [Nat.card_congr (replacements h i), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Realize all specified positive counts simultaneously on one product. -/
theorem realize [Fintype I] (n d : I → ℕ) (lo : ∀ i, 0 < d i) (hi : ∀ i, d i ≤ n i) :
    ∃ S : Profile n, (∀ i, (S i).card = d i) ∧
      (∀ w, ∃ z, admits S w z) ∧
      (∀ w, Nat.card {z // admits S w z} = ∏ i, d i) ∧
      (∀ w z, admits S w z → ∀ i, Nat.card {x // admits S (Function.update w i x) z} = d i) := by
  have choices : ∀ i, ∃ s : Finset (ZMod (n i)), s.card = d i := by
    intro i
    letI : NeZero (n i) := ⟨(lt_of_lt_of_le (lo i) (hi i)).ne'⟩
    have bound : d i ≤ (Finset.univ : Finset (ZMod (n i))).card := by
      rw [Finset.card_univ,ZMod.card]
      exact hi i
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq bound
    exact ⟨s,hs⟩
  choose T ht using choices
  refine ⟨T,ht,full T (fun i => Finset.card_pos.mp ((ht i).symm ▸ lo i)),?_,?_⟩
  · intro w
    rw [uniform]
    simp only [ht]
  · intro w z h i
    rw [cut h,ht]

end
end R2D210.Catalog
