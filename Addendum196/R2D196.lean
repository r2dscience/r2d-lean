import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
R²D Addendum 196: constructive finite replacement; not a cryptographic security theorem.
Assumes rank equivalences / routing certificates; does not verify the Python implementation.
-/
namespace R2D196

section CommonRank
variable {B M : Type*} {H : B → M → Type*} {C : B → ℕ}
variable (rank : ∀ b m, H b m ≃ Fin (C b))

def transport (m m' : M) (x : Σ b, H b m) : Σ b, H b m' :=
  ⟨x.1, (rank x.1 m').symm (rank x.1 m x.2)⟩

theorem boundary_preserved (m m' : M) (x : Σ b, H b m) :
    (transport rank m m' x).1 = x.1 := rfl

theorem rank_preserved (m m' : M) (x : Σ b, H b m) :
    rank x.1 m' (transport rank m m' x).2 = rank x.1 m x.2 := by
  simp [transport]

theorem identity_transport (m : M) (x : Σ b, H b m) :
    transport rank m m x = x := by
  rcases x with ⟨b,h⟩
  simp [transport]

theorem coherent_transport (m m' m'' : M) (x : Σ b, H b m) :
    transport rank m' m'' (transport rank m m' x) = transport rank m m'' x := by
  rcases x with ⟨b,h⟩
  simp [transport]

def transportEquiv (m m' : M) : (Σ b, H b m) ≃ (Σ b, H b m') where
  toFun := transport rank m m'
  invFun := transport rank m' m
  left_inv x := (coherent_transport rank m m' m x).trans (identity_transport rank m x)
  right_inv x := (coherent_transport rank m' m m' x).trans (identity_transport rank m' x)
end CommonRank

section Cells
variable {I J : Type*} (c : I → J → ℕ)

/-- Cell-routing certificate: change order of the two class labels, retaining the slot. -/
def transposeCells : (Σ i, Σ j, Fin (c i j)) ≃ (Σ j, Σ i, Fin (c i j)) where
  toFun x := ⟨x.2.1,x.1,x.2.2⟩
  invFun y := ⟨y.2.1,y.1,y.2.2⟩
  left_inv := by rintro ⟨i,j,r⟩; rfl
  right_inv := by rintro ⟨j,i,r⟩; rfl

variable {X Y : Type*}
variable (rows : X ≃ (Σ i, Σ j, Fin (c i j)))
variable (cols : Y ≃ (Σ j, Σ i, Fin (c i j)))

def cellTransport : X ≃ Y := (rows.trans (transposeCells c)).trans cols.symm

theorem cell_admissible (E : I → J → Prop)
    (supported : ∀ i j, 0 < c i j → E i j) (x : X) :
    E (rows x).1 (cols (cellTransport c rows cols x)).1 := by
  have hr : 0 < c (rows x).1 (rows x).2.1 :=
    Nat.zero_lt_of_lt (rows x).2.2.isLt
  have hcol : (cols (cellTransport c rows cols x)).1 = (rows x).2.1 := by
    simp [cellTransport, transposeCells]
  rw [hcol]
  exact supported _ _ hr
end Cells

section Interval

def routeSlot (s t r : ℕ) : ℕ := t+(r-s)

theorem interval_bounds (s t len r : ℕ) (lo : s ≤ r) (hi : r < s+len) :
    t ≤ routeSlot s t r ∧ routeSlot s t r < t+len := by
  unfold routeSlot
  omega

theorem interval_inverse (s t r : ℕ) (lo : s ≤ r) :
    routeSlot t s (routeSlot s t r) = r := by
  unfold routeSlot
  omega

theorem disjoint_intervals_route (s₁ s₂ t₁ t₂ l₁ l₂ r₁ r₂ : ℕ)
    (h₁ : s₁ ≤ r₁) (h₂ : r₁ < s₁+l₁)
    (h₃ : s₂ ≤ r₂) (h₄ : r₂ < s₂+l₂)
    (disjoint : t₁+l₁ ≤ t₂ ∨ t₂+l₂ ≤ t₁) :
    routeSlot s₁ t₁ r₁ ≠ routeSlot s₂ t₂ r₂ := by
  have a := interval_bounds s₁ t₁ l₁ r₁ h₁ h₂
  have b := interval_bounds s₂ t₂ l₂ r₂ h₃ h₄
  omega

end Interval
section LocalAccess

theorem swap_not_local (f g : Bool → Bool) :
    ¬ ∀ a b : Bool, f a = b ∧ g b = a := by
  intro h
  have h0 := (h false false).1
  have h1 := (h false true).1
  have bad : false = true := h0.symm.trans h1
  cases bad

theorem two_component_gain :
    min (2*2) (1*1) + min (2*1) (1*2) +
    min (1*2) (2*1) + min (1*1) (2*2) >
    (min 2 1 + min 1 2)^2 := by decide

theorem balanced_counts (a b : ℕ) (h : a=b) : 2^a = (2:ℕ)^b := by rw [h]

end LocalAccess


section FiberMatching
variable {B : Type*} (u v : B → ℕ)

def matchedOriginal (x : Σ b, Fin (min (u b) (v b))) : Σ b, Fin (u b) :=
  ⟨x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (min_le_left _ _)⟩⟩

def matchedTarget (x : Σ b, Fin (min (u b) (v b))) : Σ b, Fin (v b) :=
  ⟨x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (min_le_right _ _)⟩⟩

theorem matched_boundary (x : Σ b, Fin (min (u b) (v b))) :
    (matchedOriginal u v x).1 = (matchedTarget u v x).1 := rfl

theorem original_injective : Function.Injective (matchedOriginal u v) := by
  rintro ⟨b,r⟩ ⟨b',r'⟩ h
  have hb := congrArg Sigma.fst h
  change b = b' at hb
  subst b'
  have hv := congrArg (fun x : Σ b, Fin (u b) => x.2.val) h
  change r.val = r'.val at hv
  have hr : r = r' := Fin.ext hv
  subst r'
  rfl

theorem target_injective : Function.Injective (matchedTarget u v) := by
  rintro ⟨b,r⟩ ⟨b',r'⟩ h
  have hb := congrArg Sigma.fst h
  change b = b' at hb
  subst b'
  have hv := congrArg (fun x : Σ b, Fin (v b) => x.2.val) h
  change r.val = r'.val at hv
  have hr : r = r' := Fin.ext hv
  subst r'
  rfl

variable [Fintype B]

theorem matched_count :
    Fintype.card (Σ b, Fin (min (u b) (v b))) = ∑ b, min (u b) (v b) := by
  rw [Fintype.card_sigma]
  simp

theorem matched_optimal (D : B → Type*) [∀ b, Fintype (D b)]
    (left : ∀ b, D b → Fin (u b)) (right : ∀ b, D b → Fin (v b))
    (hl : ∀ b, Function.Injective (left b)) (hr : ∀ b, Function.Injective (right b)) :
    Fintype.card (Σ b, D b) ≤ Fintype.card (Σ b, Fin (min (u b) (v b))) := by
  rw [Fintype.card_sigma, matched_count]
  apply Finset.sum_le_sum
  intro b _
  apply le_min
  · simpa using Fintype.card_le_of_injective (left b) (hl b)
  · simpa using Fintype.card_le_of_injective (right b) (hr b)

theorem matched_exact_if_balanced (h : ∀ b, u b = v b) :
    Fintype.card (Σ b, Fin (min (u b) (v b))) =
    Fintype.card (Σ b, Fin (u b)) := by
  rw [matched_count, Fintype.card_sigma]
  simp [← h]

theorem matched_deficit_sum :
    (∑ b, u b) - (∑ b, min (u b) (v b)) = (∑ b, (u b - v b)) := by
  have hh : (∑ b, min (u b) (v b)) + (∑ b, (u b - v b)) = (∑ b, u b) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    omega
  omega

theorem matched_deficit_twice (h : (∑ b, u b) = (∑ b, v b)) :
    2*((∑ b, u b) - (∑ b, min (u b) (v b))) =
      (∑ b, ((u b-v b) + (v b-u b))) := by
  have hu := matched_deficit_sum u v
  have hv := matched_deficit_sum v u
  simp only [min_comm (v _) (u _)] at hv
  rw [Finset.sum_add_distrib]
  omega

end FiberMatching

section Multiplicity
theorem joint_capacity_ge_product (a b c d : ℕ) :
    min a b * min c d ≤ min (a*c) (b*d) := by
  apply le_min
  · exact Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
  · exact Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)

def labelCount (m : Bool) : List Bool → ℕ
  | [] => 0
  | b::bs => (if b=m then 1 else 0) + labelCount m bs

def fiberCapacity (m : Bool) : List Bool → ℕ
  | [] => 1
  | b::bs => (if b=m then 2 else 1) * fiberCapacity m bs

theorem capacity_power (m : Bool) (bs : List Bool) :
    fiberCapacity m bs = 2^(labelCount m bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b=m
    · simp [fiberCapacity, labelCount, h, ih, pow_add, Nat.mul_comm]
    · simp [fiberCapacity, labelCount, h, ih]

theorem label_partition (bs : List Bool) :
    labelCount false bs + labelCount true bs = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [labelCount] <;> omega

theorem balanced_fibers (bs : List Bool)
    (h : labelCount false bs = labelCount true bs) :
    fiberCapacity false bs = fiberCapacity true bs := by
  simp [capacity_power, h]

theorem balanced_power (bs : List Bool) (k : ℕ)
    (h : labelCount false bs = labelCount true bs) (hn : bs.length = 2*k) :
    fiberCapacity false bs = 2^k ∧ fiberCapacity true bs = 2^k := by
  have hh := label_partition bs
  have a : labelCount false bs = k := by omega
  have b : labelCount true bs = k := by omega
  simp [capacity_power, a, b]
end Multiplicity
end R2D196
