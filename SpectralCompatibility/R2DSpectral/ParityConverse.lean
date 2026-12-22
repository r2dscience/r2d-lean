import Std

/-!
# The three possible tables of positive multiplicities

Josh E. Baker · R²D Formal Foundations · Addendum 183

A setting of n switches is a Boolean list of length n. True means on.
Every count is a positive integer. When all but one switch are fixed,
the two possible completions together have four realizations.

The proof works for every positive n. Values of a table at other lengths
are immaterial. The only import is the Lean standard library.
-/

namespace R2DSpectral.ParityConverse

abbrev Table := List Bool → Int

/-- The count with the switch between a and b left free. -/
def EdgeSums (n : Nat) (f : Table) : Prop :=
  ∀ a b : List Bool, a.length + b.length + 1 = n →
    f (a ++ false :: b) + f (a ++ true :: b) = 4

def Positive (n : Nat) (f : Table) : Prop :=
  ∀ x : List Bool, x.length = n → 0 < f x

def parity (x : List Bool) : Int := (-1 : Int) ^ x.count true

def family (c : Int) (x : List Bool) : Int := 2 + c * parity x

theorem parity_off (x : List Bool) : parity (false :: x) = parity x := by
  simp [parity, List.count_cons]

theorem parity_on (x : List Bool) : parity (true :: x) = -parity x := by
  simp [parity, List.count_cons, Int.pow_succ]

theorem parity_sign (x : List Bool) : parity x = 1 ∨ parity x = -1 := by
  induction x with
  | nil => exact Or.inl rfl
  | cons b x ih =>
    cases b
    · rwa [parity_off]
    · rw [parity_on]
      omega

theorem flip (a b : List Bool) :
    parity (a ++ true :: b) = -parity (a ++ false :: b) := by
  simp [parity, List.count_append, List.count_cons, ← Nat.add_assoc, Int.pow_succ]

/-- Every signed coefficient gives the required sums, before positivity. -/
theorem family_edges (n : Nat) (c : Int) : EdgeSums n (family c) := by
  intro a b _
  unfold family
  rw [flip, Int.mul_neg]
  omega

/-- The all-off entry determines all entries by single-switch comparisons. -/
theorem determined (n : Nat) (f : Table) (h : EdgeSums n f)
    (x : List Bool) (hx : x.length = n) :
    f x = family (f (List.replicate n false) - 2) x := by
  induction n generalizing f x with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero hx
    simp [this, family, parity]
    omega
  | succ n ih =>
    have hs : EdgeSums n (fun y => f (false :: y)) := by
      intro a b hab
      exact h (false :: a) b (by simp only [List.length_cons]; omega)
    cases x with
    | nil => simp at hx
    | cons bit y =>
      have hy : y.length = n := by simpa using hx
      have hf := ih _ hs y hy
      rw [List.replicate_succ]
      cases bit
      · unfold family at hf ⊢
        rwa [parity_off]
      · have he : f (false :: y) + f (true :: y) = 4 :=
          h [] y (by simp [hy])
        unfold family at hf ⊢
        rw [parity_on, Int.mul_neg]
        omega

/-- Complete classification, in both directions, for n ≥ 1. -/
theorem classification (n : Nat) (hn : 0 < n) (f : Table) :
    Positive n f ∧ EdgeSums n f ↔
    ∃ c : Int, (c = -1 ∨ c = 0 ∨ c = 1) ∧
      ∀ x : List Bool, x.length = n → f x = family c x := by
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨f (List.replicate n false) - 2, ?_, determined n f he⟩
    cases n with
    | zero => omega
    | succ k =>
      let y := List.replicate k false
      have hoff := hp (false :: y) (by simp [y])
      have hon := hp (true :: y) (by simp [y])
      have hs : f (false :: y) + f (true :: y) = 4 := he [] y (by simp [y])
      rw [List.replicate_succ]
      change f (false :: y) - 2 = -1 ∨ f (false :: y) - 2 = 0 ∨ f (false :: y) - 2 = 1
      omega
  · rintro ⟨c, hc, hf⟩
    constructor
    · intro x hx
      rw [hf x hx]
      unfold family
      rcases parity_sign x with h | h <;> rw [h] <;> simp <;> omega
    · intro a b hab
      rw [hf _ (by simp; omega), hf _ (by simp; omega)]
      exact family_edges n c a b hab

/-- Distinct coefficients really do give distinct tables on a fixed cube. -/
theorem coefficient_unique (n : Nat) (c d : Int)
    (h : ∀ x : List Bool, x.length = n → family c x = family d x) : c = d := by
  have he := h (List.replicate n false) (by simp)
  simpa [family, parity, List.count_replicate] using he

theorem eight_switches (f : Table) :
    Positive 8 f ∧ EdgeSums 8 f ↔
    ∃ c : Int, (c = -1 ∨ c = 0 ∨ c = 1) ∧
      ∀ x : List Bool, x.length = 8 → f x = 2 + c * (-1 : Int) ^ x.count true :=
  classification 8 (by decide) f


/-- The other two tables differ by swapping off and on at the first site. -/
theorem reverse_first (c : Int) (b : Bool) (x : List Bool) :
    family c ((!b) :: x) = family (-c) (b :: x) := by
  cases b <;> simp [family, parity_off, parity_on, Int.mul_neg, Int.neg_mul]

/-! ## All proper partial assignments

A fixed switch is written "some b". A free switch is written "none".
The count depends only on how many switches are free.
-/

abbrev Pattern := List (Option Bool)

def completions (f : Table) : Pattern → Int
  | [] => f []
  | some b :: p => completions (fun x => f (b :: x)) p
  | none :: p => completions (fun x => f (false :: x)) p +
                 completions (fun x => f (true :: x)) p

def ProperCounts (n : Nat) (f : Table) : Prop :=
  ∀ p : Pattern, p.length = n → none ∈ p → completions f p = 2 * 2 ^ p.count none

theorem fixed (f : Table) (x : List Bool) :
    completions f (x.map some) = f x := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih => exact ih (fun y => f (b :: y))

theorem one_free (f : Table) (a b : List Bool) :
    completions f (a.map some ++ none :: b.map some) =
    f (a ++ false :: b) + f (a ++ true :: b) := by
  induction a generalizing f with
  | nil =>
    simp only [List.map_nil, List.nil_append, completions, fixed]
  | cons bit a ih => exact ih (fun y => f (bit :: y))

theorem counts_edges (n : Nat) (f : Table) (h : ProperCounts n f) : EdgeSums n f := by
  intro a b hab
  have hs := h (a.map some ++ none :: b.map some) (by simp; omega) (by simp)
  rw [one_free, List.count_append, List.count_cons_self,
      List.count_eq_zero.mpr (by simp), List.count_eq_zero.mpr (by simp)] at hs
  exact hs

theorem all_patterns (c : Int) (p : Pattern) :
    completions (family c) p = 2 * 2 ^ p.count none +
      (if none ∈ p then 0 else c * parity (p.filterMap id)) := by
  induction p generalizing c with
  | nil => simp [completions, family]
  | cons bit p ih =>
    have hoff : (fun x => family c (false :: x)) = family c := by
      funext x
      simp [family, parity_off]
    have hon : (fun x => family c (true :: x)) = family (-c) := by
      funext x
      simp [family, parity_on, Int.mul_neg, Int.neg_mul]
    cases bit with
    | none =>
      simp only [completions, hoff, hon, ih, List.count_cons_self, Int.pow_succ]
      by_cases h : none ∈ p <;> simp [h, Int.neg_mul] <;> omega
    | some b =>
      cases b <;> simp [completions, hoff, hon, ih, List.count_cons, parity_off,
                        parity_on, Int.mul_neg, Int.neg_mul]

theorem completions_agree (f g : Table) (p : Pattern)
    (h : ∀ x : List Bool, x.length = p.length → f x = g x) :
    completions f p = completions g p := by
  induction p generalizing f g with
  | nil => exact h [] rfl
  | cons bit p ih =>
    have hh (b : Bool) := ih (fun x => f (b :: x)) (fun x => g (b :: x))
      (fun x hx => h (b :: x) (by simp [hx]))
    cases bit with
    | some b => exact hh b
    | none => simp only [completions, hh false, hh true]

theorem proper_iff_edges (n : Nat) (f : Table) : ProperCounts n f ↔ EdgeSums n f := by
  refine ⟨counts_edges n f, ?_⟩
  intro h p hp hfree
  subst n
  rw [completions_agree f _ p (determined p.length f h), all_patterns, if_pos hfree, Int.add_zero]

/-- All proper counts together leave exactly three positive integer tables. -/
theorem eight_all_counts (f : Table) :
    Positive 8 f ∧ ProperCounts 8 f ↔
    ∃ c : Int, (c = -1 ∨ c = 0 ∨ c = 1) ∧
      ∀ x : List Bool, x.length = 8 → f x = 2 + c * (-1 : Int) ^ x.count true := by
  rw [proper_iff_edges, eight_switches]

end R2DSpectral.ParityConverse
