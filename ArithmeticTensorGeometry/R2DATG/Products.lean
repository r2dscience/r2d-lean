import R2DATG.SharedIndex

/-!
# Shared indices of arbitrary size

One shared-index factor has a nonempty list of sites. We distinguish its
first site just to state the diagonal test. A coordinate at a site is
encoded by a fixed-length base-six word. At each digit the local selection
is the isolating peer pair from the original six-direction count.

Different factors may use different lists of sites. A site incident to two
factors has two coordinates. Combining them imposes no equality between the
two local coordinates.
-/

namespace R2DATG.Products

open R2DATG.SharedIndex R2DATG.Direction

/-- Least significant digit first. Every digit names one of the six marks. -/
def digit (x : Nat) : Nat → Mark
  | 0 => ⟨x % 6, Nat.mod_lt _ (by decide)⟩
  | j+1 => digit (x / 6) j

theorem digits_injective (r x y : Nat) (hx : x < 6^r) (hy : y < 6^r)
    (e : ∀ j, j < r → digit x j = digit y j) : x = y := by
  induction r generalizing x y with
  | zero =>
    simp only [Nat.pow_zero] at hx hy
    omega
  | succ r ih =>
    rw [Nat.pow_succ] at hx hy
    have hd : x / 6 = y / 6 := by
      apply ih
      · exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
      · exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hy
      · exact fun j h => e (j+1) (by omega)
    have hm : x % 6 = y % 6 := congrArg Fin.val (e 0 (by omega))
    omega

theorem mark_injective : ∀ a b : Mark, unitMask a = unitMask b → a = b := by decide

theorem mark_atom : ∀ a : Mark, unitMask a ∈ atoms := by decide

def slot {d : Nat} (j : Nat) (x : Fin d) := unitMask (digit x.val j)

/-- A local selection for one factor at digit j. -/
def selected {d : Nat} (j : Nat) (xs : List (Fin d)) : Int :=
  M ((xs.map (slot j)).map representative)

theorem selected_at {d : Nat} (j : Nat) (x : Fin d) (xs : List (Fin d)) :
    selected j (x :: xs) =
    if ∀ y ∈ xs, slot j y = slot j x then 1 else 0 := by
  have hx : ∀ a ∈ xs.map (slot j), a ∈ atoms := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact mark_atom _
  rw [selected, List.map_cons, recover_six (slot j x) _ (mark_atom _) hx]
  simp only [List.forall_mem_map]

/-- Equality on the diagonal means equality of all local labels. -/
def D {α : Type} [DecidableEq α] (x : α) (xs : List α) : Int :=
  if ∀ y ∈ xs, y = x then 1 else 0

theorem product_indicators {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :
    product (xs.map fun j => if p j then 1 else 0) =
    if ∀ j ∈ xs, p j then 1 else 0 := by
  induction xs with
  | nil => simp [product]
  | cons j js ih =>
    rw [List.map_cons, product, ih]
    by_cases h : p j <;> simp [h]

/-- Select d distinct words from r copies of the six-direction comparison.
The resulting entries on any positive number of sites are exactly D(d). -/
theorem shared_index {d : Nat} (r : Nat) (hd : d ≤ 6^r) (x : Fin d) (xs : List (Fin d)) :
    product ((List.range r).map fun j => selected j (x::xs)) = D x xs := by
  have h : (∀ j ∈ List.range r, ∀ y ∈ xs, slot j y = slot j x) ↔
      ∀ y ∈ xs, y = x := by
    constructor
    · intro all y hy
      apply Fin.ext
      apply digits_injective r y.val x.val (Nat.lt_of_lt_of_le y.isLt hd)
        (Nat.lt_of_lt_of_le x.isLt hd)
      intro j hj
      exact mark_injective _ _ (all j (List.mem_range.mpr hj) y hy)
    · intro all j _ y hy
      rw [all y hy]
  simp only [selected_at, product_indicators, h, D]
  split <;> simp_all

theorem arbitrary_size (d : Nat) :
    ∃ r : Nat, ∀ (x : Fin d) (xs : List (Fin d)),
      product ((List.range r).map fun j => selected j (x::xs)) = D x xs :=
  ⟨d, shared_index d (Nat.le_of_lt (Nat.lt_pow_self (by decide)))⟩


/-- Pairing labels at the same sites gives the product of diagonals. -/
theorem paired {α β : Type} [DecidableEq α] [DecidableEq β]
    (x : α × β) (xs : List (α × β)) :
    D x xs = D x.1 (xs.map Prod.fst) * D x.2 (xs.map Prod.snd) := by
  have h : (∀ y ∈ xs, y = x) ↔
      (∀ y ∈ xs, y.1 = x.1) ∧ (∀ y ∈ xs, y.2 = x.2) := by
    constructor
    · intro a
      exact ⟨fun y hy => congrArg Prod.fst (a y hy), fun y hy => congrArg Prod.snd (a y hy)⟩
    · exact fun a y hy => Prod.ext (a.1 y hy) (a.2 y hy)
  simp only [D, List.forall_mem_map, h]
  split
  · rename_i hboth
    rw [if_pos hboth.1, if_pos hboth.2, Int.one_mul]
  · rename_i hn
    split
    · rename_i hl
      rw [if_neg (fun hr => hn ⟨hl,hr⟩), Int.mul_zero]
    · rw [Int.zero_mul]

/-- A single entry of a shared-index factor at its participating sites. -/
structure Factor where
  d : Nat
  r : Nat
  fits : d ≤ 6^r
  first : Fin d
  others : List (Fin d)

def Factor.target (a : Factor) : Int := D a.first a.others

def Factor.copies (a : Factor) : List Int :=
  (List.range a.r).map fun j => selected j (a.first :: a.others)

theorem product_append (u v : List Int) :
    product (u ++ v) = product u * product v := by
  induction u with
  | nil => simp [product]
  | cons i is ih => simp only [List.cons_append, product, ih, Int.mul_assoc]

/-- Each factor can use its own number of sites and its own alphabet.
The entry of the tensor product is obtained by independent selections. -/
theorem combined (fs : List Factor) :
    product (fs.flatMap Factor.copies) = product (fs.map Factor.target) := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    rw [List.flatMap_cons, product_append, ih, List.map_cons, product,
      Factor.copies, shared_index a.r a.fits, Factor.target]


/-! ## Labels readable without any restriction

All possible complete context lists are considered here. Including an
opposite pair at every site on one side of a cut gives a single setting
on that side compatible with every supported setting on the other.
-/

def allowed (xs : List Site) := ∃ b : Mark, ∀ u ∈ xs, mixed b u.1 u.2 = true

theorem supported (xs : List Site) :
    E xs = 1 ↔ allowed xs := by
  have c : ∀ s ∈ closed, yes s = 1 ↔ ∃ b ∈ List.finRange 6, includes s (unitMask b) := by
    decide +kernel
  unfold E allowed
  rw [c _ (common_closed xs)]
  have all : ∀ b : Mark, b ∈ List.finRange 6 := by decide
  simp only [common_correct, all, true_and]

theorem supported_count (xs : List Site) : 0 < M xs ↔ allowed xs :=
  (same_support xs).symm.trans (supported xs)

def neutral (n : Nat) : List Site := List.replicate n (0,5)

theorem neutral_all (b : Mark) (n : Nat) : ∀ u ∈ neutral n, mixed b u.1 u.2 = true := by
  intro u hu
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu
  have h : ∀ a : Mark, mixed a 0 5 = true := by decide
  exact h b

theorem neutral_right (xs : List Site) (n : Nat) :
    allowed (xs ++ neutral n) ↔ allowed xs := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨b, fun u hu => h u (List.mem_append_left _ hu)⟩
  · rintro ⟨b,h⟩
    exact ⟨b, fun u hu => (List.mem_append.mp hu).elim (h u) (neutral_all b n u)⟩

theorem neutral_left (xs : List Site) (n : Nat) :
    allowed (neutral n ++ xs) ↔ allowed xs := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨b, fun u hu => h u (List.mem_append_right _ hu)⟩
  · rintro ⟨b,h⟩
    exact ⟨b, fun u hu => (List.mem_append.mp hu).elim (neutral_all b n u) (h u)⟩

/-- At a cut into p sites and q sites a label common to both
unrestricted sides is constant on all supported assignments. -/
theorem constant_on_support {α : Type} (p q : Nat) (f g : List Site → α)
    (h : ∀ x y : List Site, x.length = p → y.length = q → E (x ++ y) = 1 → f x = g y) :
    (∀ x : List Site, x.length = p → E x = 1 → f x = g (neutral q)) ∧
    (∀ y : List Site, y.length = q → E y = 1 → g y = g (neutral q)) := by
  have nl (n : Nat) : (neutral n).length = n := List.length_replicate ..
  have left : ∀ x : List Site, x.length = p → E x = 1 → f x = g (neutral q) := by
    intro x hx he
    exact h x _ hx (nl q) ((supported _).mpr ((neutral_right _ _).mpr ((supported _).mp he)))
  refine ⟨left, ?_⟩
  intro y hy he
  have a := h _ y (nl p) hy ((supported _).mpr ((neutral_left _ _).mpr ((supported _).mp he)))
  exact a.symm.trans (left _ (nl p) ((supported _).mpr ⟨0,neutral_all _ _⟩))

end R2DATG.Products
