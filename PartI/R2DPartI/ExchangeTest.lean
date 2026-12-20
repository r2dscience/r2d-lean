import R2DPartI.Boundary

/-!
# An exchange test for assignments of occupied places

The enclosure supplies finite places X, roles R, and a fixed reading
w x r for the pairing of x with r. A realization matches each place to
one role and uses every role exactly once. For the universal criterion
the enclosure must permit **every** bijection X ≃ R. A single specified
bijection e witnesses equal cardinality, including the empty case.

Invariance of an additive total is equivalent to a rectangle equality.
For a partition into any set of classes the stronger conclusion is that
the classification factors through places alone or roles alone.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.ExchangeTest
open Finset
open scoped Classical

variable {X R M G : Type}

section Additive
variable [AddCommGroup G]

def total [Fintype X] (w : X → R → G) (σ : X ≃ R) : G := ∑ x, w x (σ x)

def Invariant [Fintype X] (w : X → R → G) : Prop :=
  ∀ σ τ : X ≃ R, total w σ = total w τ

def Rectangles (w : X → R → G) : Prop :=
  ∀ x y r s, w x r + w y s = w x s + w y r

def Separated (w : X → R → G) : Prop :=
  ∃ a : X → G, ∃ b : R → G, ∀ x r, w x r = a x + b r

/-- Each individual comparison requires only the displayed two
assignments to be admissible. The other places cancel. -/
theorem swap_test [Fintype X] (w : X → R → G) (σ : X ≃ R) (x y : X) :
    total w σ = total w ((Equiv.swap x y).trans σ) ↔
      w x (σ x) + w y (σ y) = w x (σ y) + w y (σ x) := by
  by_cases h : y = x
  · subst y
    simp
  have hx : x ∈ (univ : Finset X) := mem_univ _
  have hy : y ∈ univ.erase x := mem_erase.mpr ⟨h, mem_univ _⟩
  have rest : ∑ z ∈ (univ.erase x).erase y, w z (σ (Equiv.swap x y z)) =
      ∑ z ∈ (univ.erase x).erase y, w z (σ z) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨zy, hzx⟩ := mem_erase.mp hz
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hzx).1 zy]
  unfold total
  simp only [Equiv.trans_apply, ← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy,
    Equiv.swap_apply_left, Equiv.swap_apply_right, rest, ← add_assoc, add_left_inj]

omit [AddCommGroup G] in
/-- Any two distinct places can be assigned any two distinct roles.
The proof constructs a full matching by adjusting the given one. -/
theorem extend_pair (e : X ≃ R) {x y : X} {r s : R} (hxy : x ≠ y) (hrs : r ≠ s) :
    ∃ σ : X ≃ R, σ x = r ∧ σ y = s := by
  let f := e.trans (Equiv.swap (e x) r)
  have hx : f x = r := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f y) s), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (f.injective.ne hxy) (hx ▸ hrs)]
  exact hx

theorem necessary [Fintype X] (e : X ≃ R) {w : X → R → G} (h : Invariant w) :
    Rectangles w := by
  intro x y r s
  by_cases hxy : x = y
  · subst y
    exact add_comm _ _
  by_cases hrs : r = s
  · subst s
    rfl
  obtain ⟨σ, hx, hy⟩ := extend_pair e hxy hrs
  simpa only [hx, hy] using (swap_test w σ x y).mp (h _ _)

/-- One reference place and role suffice. Only rectangles whose other
corner is off the reference row and column need checking. -/
theorem anchored {w : X → R → G} (x₀ : X) (r₀ : R)
    (h : ∀ x r, x ≠ x₀ → r ≠ r₀ → w x r + w x₀ r₀ = w x r₀ + w x₀ r) :
    Separated w := by
  refine ⟨fun x => w x r₀, fun r => w x₀ r - w x₀ r₀, fun x r => ?_⟩
  rw [← add_sub_assoc, eq_sub_iff_add_eq]
  by_cases hx : x = x₀
  · subst x
    exact add_comm _ _
  by_cases hr : r = r₀
  · subst r
    rfl
  exact h x r hx hr

theorem separate (e : X ≃ R) {w : X → R → G} (h : Rectangles w) : Separated w := by
  cases isEmpty_or_nonempty X with
  | inl none => exact ⟨fun _ => 0, fun _ => 0, fun x => isEmptyElim x⟩
  | inr some =>
    obtain ⟨x₀⟩ := some
    exact anchored x₀ (e x₀) (fun x r _ _ => h x x₀ r (e x₀))

theorem sum_formula [Fintype X] [Fintype R] {w : X → R → G}
    (a : X → G) (b : R → G) (h : ∀ x r, w x r = a x + b r) (σ : X ≃ R) :
    total w σ = (∑ x, a x) + ∑ r, b r := by
  unfold total
  simp_rw [h]
  rw [sum_add_distrib, Equiv.sum_comp]

theorem sufficient [Fintype X] [Fintype R] {w : X → R → G} (h : Separated w) :
    Invariant w := by
  obtain ⟨a, b, hab⟩ := h
  exact fun σ τ => (sum_formula a b hab σ).trans (sum_formula a b hab τ).symm

theorem invariant_iff_rectangles [Fintype X] [Fintype R] (e : X ≃ R) (w : X → R → G) :
    Invariant w ↔ Rectangles w :=
  ⟨necessary e, fun h => sufficient (separate e h)⟩

theorem invariant_iff_separated [Fintype X] [Fintype R] (e : X ≃ R) (w : X → R → G) :
    Invariant w ↔ Separated w :=
  ⟨fun h => separate e (necessary e h), sufficient⟩

theorem anchored_iff [Fintype X] [Fintype R] (e : X ≃ R) (w : X → R → G)
    (x₀ : X) (r₀ : R) :
    Invariant w ↔
      ∀ x r, x ≠ x₀ → r ≠ r₀ → w x r + w x₀ r₀ = w x r₀ + w x₀ r :=
  ⟨fun h x r _ _ => necessary e h x x₀ r r₀, fun h => sufficient (anchored x₀ r₀ h)⟩

end Additive

def indicator (read : X → R → M) (c : M) (x : X) (r : R) : ℤ :=
  if read x r = c then 1 else 0

def AllCounts [Fintype X] (read : X → R → M) : Prop :=
  ∀ c, Invariant (indicator read c)

def ByPlace (read : X → R → M) : Prop := ∀ x r s, read x r = read x s

def ByRole (read : X → R → M) : Prop := ∀ x y r, read x r = read y r

/-- A change of class between two roles in one row fixes the first
role's class in every row. -/
theorem column_fixed [Fintype X] (e : X ≃ R) {read : X → R → M}
    (h : AllCounts read) {x : X} {r s : R} (hne : read x r ≠ read x s) (y : X) :
    read y r = read x r := by
  have t := necessary e (h (read x r)) x y r s
  simp only [indicator, if_pos rfl, if_true, if_neg hne.symm] at t
  by_contra bad
  rw [if_neg bad] at t
  split at t <;> omega

/-- Either all rows are constant, or all columns are constant.
The same choice works simultaneously for all classes. -/
theorem rigidity [Fintype X] (e : X ≃ R) {read : X → R → M}
    (h : AllCounts read) : ByPlace read ∨ ByRole read := by
  by_cases fixed : ByPlace read
  · exact Or.inl fixed
  right
  unfold ByPlace at fixed
  push_neg at fixed
  obtain ⟨x, r, s, ne⟩ := fixed
  have same (y : X) (t : R) : read y t = read x t := by
    by_cases ht : read x t = read x r
    · exact column_fixed e h (ht ▸ ne : read x t ≠ read x s) y
    · exact column_fixed e h ht y
  exact fun y z t => (same y t).trans (same z t).symm

theorem all_counts_iff [Fintype X] [Fintype R] (e : X ≃ R) (read : X → R → M) :
    AllCounts read ↔ ByPlace read ∨ ByRole read := by
  refine ⟨rigidity e, fun h c => (invariant_iff_rectangles e _).mpr ?_⟩
  intro x y r s
  rcases h with h | h
  · simp only [indicator, h x r s, h y r s]
  · simp only [indicator, h x y r, h x y s, add_comm]

/-- Indicator totals are the actual fiber counts converted to integers. -/
theorem indicator_count [Fintype X] (read : X → R → M) (c : M) (σ : X ≃ R) :
    total (indicator read c) σ = (fiberCount (fun x => read x (σ x)) c : ℤ) := by
  unfold total indicator fiberCount
  rw [Fintype.card_subtype, sum_boole]

theorem fiber_counts_iff [Fintype X] [Fintype R] (e : X ≃ R) (read : X → R → M) :
    (∀ c, ∀ σ τ : X ≃ R, fiberCount (fun x => read x (σ x)) c =
      fiberCount (fun x => read x (τ x)) c) ↔ ByPlace read ∨ ByRole read := by
  rw [← all_counts_iff e]
  simp only [AllCounts, Invariant, indicator_count, Int.ofNat_inj]

/-- If neither coordinate suffices, then one exchange with the chosen
reference place changes a class count. The matching before the exchange
can be chosen to assign the specified reference role to that place. -/
theorem witness [Fintype X] [Fintype R] (e : X ≃ R) (read : X → R → M)
    (hp : ¬ ByPlace read) (hr : ¬ ByRole read) (x₀ : X) (r₀ : R) :
    ∃ (c : M) (σ : X ≃ R) (x : X), x ≠ x₀ ∧ σ x₀ = r₀ ∧
      total (indicator read c) σ ≠
        total (indicator read c) ((Equiv.swap x x₀).trans σ) := by
  have fail := (all_counts_iff e read).not.mpr (not_or.mpr ⟨hp,hr⟩)
  obtain ⟨c, hc⟩ := Classical.not_forall.mp fail
  rw [anchored_iff e _ x₀ r₀] at hc
  push_neg at hc
  obtain ⟨x,r,hx,hr',bad⟩ := hc
  obtain ⟨σ,h₁,h₂⟩ := extend_pair e hx hr'
  refine ⟨c,σ,x,hx,h₂,?_⟩
  rw [ne_eq, swap_test, h₁, h₂]
  exact bad

/-- Omitting any one nontrivial rectangle from this fixed anchored
family permits a binary counterexample concentrated at its free corner.
This claim concerns the stated family, without optimizing over designs. -/
theorem indispensable [Fintype X] (e : X ≃ R) {x₀ x : X} {r₀ r : R}
    (hx : x ≠ x₀) (hr : r ≠ r₀) :
    ∃ w : X → R → ℤ, (∀ i j, w i j = 0 ∨ w i j = 1) ∧
      (∀ i j, (i,j) ≠ (x,r) → w i j + w x₀ r₀ = w i r₀ + w x₀ j) ∧
      ¬ Invariant w := by
  let w := fun i j => if (i,j) = (x,r) then (1 : ℤ) else 0
  have row (j : R) : w x₀ j = 0 := if_neg (fun he => hx (congrArg Prod.fst he).symm)
  have col (i : X) : w i r₀ = 0 := if_neg (fun he => hr (congrArg Prod.snd he).symm)
  refine ⟨w, fun i j => ?_, ?_, ?_⟩
  · unfold w
    split <;> simp
  · intro i j h
    rw [row, col, row, show w i j = 0 from if_neg h]
  · intro inv
    have test := necessary e inv x x₀ r r₀
    rw [row, col, row, show w x r = 1 from if_pos rfl] at test
    contradiction

/-- Three cyclic assignments on three places collectively realize all
nine possible pairings. The class has size one in every such assignment.
A reflection, admitted only in the unrestricted comparison, has size
three. Separate coverage of the pairs does not imply free exchange. -/
theorem restricted_example :
    let w := fun i j : Fin 3 => if (i.val + j.val) % 3 = 0 then (1 : ℤ) else 0
    let a : Equiv.Perm (Fin 3) := Equiv.refl _
    let b := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
    let c := b.symm
    let d := Equiv.swap (1 : Fin 3) 2
    (∀ i j, a i = j ∨ b i = j ∨ c i = j) ∧
    total w a = 1 ∧ total w b = 1 ∧ total w c = 1 ∧ total w d = 3 := by
  decide +kernel

end R2D.PartI.ExchangeTest
