import Std

/-!
# Common branch counts and the distinctions visible at a cut

Finite counting results for *R²D and Arithmetic Tensor Geometry*. A tag is visible
on both sides of the cut. A word with k tags U has k positions using the U
alphabet and n−k positions using the V alphabet. The two cuts can use different
alphabets, but the enclosing record fixes one k.

These are exact natural-number inequalities. The passage to logarithmic rates
and the geometric valuation are separate arguments in the accompanying text.
-/

namespace R2DATG.Counting

/-- Count labeled words by their first tag. The U and V alphabets are
disjoint and have sizes u and v. The empty word has no U tags. -/
def words (u v : Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => v * words u v n 0
  | n+1, k+1 => u * words u v n k + v * words u v n (k+1)

/-- One letter per tag gives the binomial coefficient. -/
def binom := words 1 1

theorem words_outside (u v n k : Nat) (h : n < k) : words u v n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [words]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [words, ih k (by omega), ih (k+1) (by omega)]
      simp

@[simp] theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, words, show words 1 1 n 0 = 1 from ih]

theorem pascal (n k : Nat) :
    binom (n+1) (k+1) = binom n k + binom n (k+1) := by
  simp [binom, words]

theorem words_formula (u v n k : Nat) :
    words u v n k = binom n k * u^k * v^(n-k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [words, binom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [words, ih]
      simp [Nat.pow_succ, Nat.mul_comm]
    | succ k =>
      rw [words, ih, ih, pascal, Nat.add_mul, Nat.add_mul, Nat.pow_succ u,
          Nat.succ_sub_succ_eq_sub]
      congr 1
      · ac_rfl
      · by_cases h : k < n
        · have hv : v^(n-k) = v^(n-(k+1)) * v := by
            exact (congrArg (v ^ ·) (show n-k = n-(k+1)+1 by omega)).trans
              (Nat.pow_succ v _)
          rw [hv]
          ac_rfl
        · have hz : binom n (k+1) = 0 := words_outside 1 1 n (k+1) (by omega)
          simp [hz]

/-- Count the choices of a distinguished U-position in two ways. -/
theorem adjacent (n k : Nat) :
    binom n (k+1) * (k+1) + binom n k * k = binom n k * n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binom, words]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [pascal]
      simp at h ⊢
      omega
    | succ k =>
      have h := ih k
      have g := ih (k+1)
      rw [pascal, pascal]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at h g ⊢
      omega

theorem rising (n k : Nat) (h : k+k+1 ≤ n) :
    binom n k ≤ binom n (k+1) := by
  have b := Nat.mul_le_mul_left (binom n k) h
  have e := adjacent n k
  apply Nat.le_of_mul_le_mul_right (c := k+1) _ (by omega)
  simp only [Nat.mul_add, Nat.mul_one] at b e ⊢
  omega

theorem falling (n k : Nat) (h : n ≤ k+k+1) :
    binom n (k+1) ≤ binom n k := by
  have b := Nat.mul_le_mul_left (binom n k) h
  have e := adjacent n k
  apply Nat.le_of_mul_le_mul_right (c := k+1) _ (by omega)
  simp only [Nat.mul_add, Nat.mul_one] at b e ⊢
  omega

theorem central_max (n k : Nat) : binom n k ≤ binom n (n/2) := by
  by_cases h : k ≤ n/2
  · suffices ∀ d, k+d ≤ n/2 → binom n k ≤ binom n (k+d) by
      simpa [Nat.add_sub_of_le h] using this (n/2-k) (by omega)
    intro d
    induction d with
    | zero => exact fun _ => Nat.le_refl _
    | succ d ih =>
      intro hd
      exact Nat.le_trans (ih (by omega)) (rising n (k+d) (by omega))
  · suffices ∀ d, binom n (n/2+d) ≤ binom n (n/2) by
      simpa [Nat.add_sub_of_le (show n/2 ≤ k by omega)] using this (k-n/2)
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (falling n (n/2+d) (by omega)) ih


/-- Inclusive prefix: sum rows at tags 0 through k. -/
def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => partialSum f k + f (k+1)

theorem prefix_next (u v n k : Nat) :
    partialSum (words u v (n+1)) k + u * words u v n k =
    (u+v) * partialSum (words u v n) k := by
  induction k with
  | zero =>
    simp only [partialSum, words, Nat.add_mul]
    omega
  | succ k ih =>
    rw [partialSum, partialSum, words, Nat.mul_add, Nat.add_mul u v (words u v n (k+1))]
    omega

theorem independent_total (u v n : Nat) :
    partialSum (words u v n) n = (u+v)^n := by
  induction n with
  | zero => simp [partialSum, words]
  | succ n ih =>
    have h := prefix_next u v n (n+1)
    rw [show partialSum (words u v n) (n+1) =
        partialSum (words u v n) n + words u v n (n+1) from rfl,
        ih, words_outside _ _ n (n+1) (by omega)] at h
    simpa [Nat.pow_succ, Nat.mul_comm] using h

theorem prefix_upper (f : Nat → Nat) (b k : Nat) (h : ∀ i, f i ≤ b) :
    partialSum f k ≤ (k+1)*b := by
  induction k with
  | zero => simpa [partialSum] using h 0
  | succ k ih =>
    rw [partialSum, Nat.succ_mul]
    exact Nat.add_le_add ih (h _)

theorem prefix_at_least (f : Nat → Nat) (k n : Nat) (h : k ≤ n) :
    f k ≤ partialSum f n := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    simp [this, partialSum]
  | succ n ih =>
    rw [partialSum]
    by_cases hk : k = n+1
    · rw [hk]
      omega
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem central_bounds (n : Nat) :
    2^n ≤ (n+1) * binom n (n/2) ∧ binom n (n/2) ≤ 2^n := by
  have h : partialSum (binom n) n = 2^n := independent_total 1 1 n
  rw [← h]
  exact ⟨prefix_upper _ _ _ (central_max n), prefix_at_least _ _ _ (by omega)⟩

/-- Both projections use the same number k of U occurrences. -/
def joint (n k : Nat) := words 2 1 n k * words 1 2 n k

theorem joint_formula (n k : Nat) (h : k ≤ n) :
    joint n k = (binom n k)^2 * 2^n := by
  rw [joint, words_formula, words_formula]
  have hp : 2^k * 2^(n-k) = 2^n := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  simp only [Nat.one_pow, Nat.mul_one, Nat.mul_mul_mul_comm (binom n k) (2^k)
    (binom n k) (2^(n-k)), hp, Nat.pow_two]

theorem joint_max (n k : Nat) (h : k ≤ n) : joint n k ≤ joint n (n/2) := by
  rw [joint_formula _ _ h, joint_formula _ _ (by omega), Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (central_max ..) (central_max ..))

/-- The finite squeeze underlying the common-composition value log₂ 8. -/
theorem joint_bounds (n : Nat) :
    8^n ≤ (n+1)^2 * joint n (n/2) ∧ joint n (n/2) ≤ 8^n := by
  have h : 8^n = (2^n * 2^n) * 2^n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
  have ⟨l, u⟩ := central_bounds n
  rw [h, joint_formula _ _ (by omega), Nat.pow_two, Nat.pow_two]
  constructor
  · rw [← Nat.mul_assoc, Nat.mul_mul_mul_comm (n+1) (n+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul l l)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul u u)

/-- Multiplying the unrestricted cut totals gives 9^n rather than the
common-composition product. They differ even at finite positive n. -/
theorem separate_cuts (n : Nat) :
    partialSum (words 2 1 n) n * partialSum (words 1 2 n) n = 9^n := by
  rw [independent_total, independent_total, ← Nat.mul_pow]

theorem strict_gap (n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    joint n k < partialSum (words 2 1 n) n * partialSum (words 1 2 n) n := by
  rw [separate_cuts]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (joint_max n k hk) (joint_bounds n).2)
    (Nat.pow_lt_pow_left (by decide) (by omega))


/-! ## Parity as the least distinction preserving completions -/

def parity : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ parity bs

theorem parity_append (xs ys : List Bool) :
    parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih, Bool.xor_assoc]

/-- Every word of length n, with no parity test yet. -/
def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

theorem binaryWords_length (n : Nat) : (binaryWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binaryWords, ih, Nat.pow_succ, Nat.mul_two]

theorem binaryWords_mem (n : Nat) (w : List Bool) :
    w ∈ binaryWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [binaryWords]
  | succ n ih =>
    cases w with
    | nil => simp [binaryWords]
    | cons b bs => cases b <;> simp [binaryWords, ih]

theorem binaryWords_nodup (n : Nat) : (binaryWords n).Nodup := by
  unfold List.Nodup
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    rw [binaryWords, List.pairwise_append]
    refine ⟨ih.map _ (by simp), ih.map _ (by simp), ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

/-- A nonempty block with prescribed parity, enumerated by the free suffix. -/
def block (n : Nat) (t : Bool) :=
  (binaryWords n).map (fun w => (t ^^ parity w) :: w)

theorem block_count (n : Nat) (t : Bool) : (block n t).length = 2^n := by
  simp [block, binaryWords_length]

theorem block_nodup (n : Nat) (t : Bool) : (block n t).Nodup := by
  unfold block List.Nodup
  apply List.Pairwise.map _ _ (binaryWords_nodup n)
  intro a b h e
  exact h (List.cons.inj e).2

theorem block_mem (n : Nat) (t : Bool) (w : List Bool) :
    w ∈ block n t ↔ w.length = n+1 ∧ parity w = t := by
  cases w with
  | nil => simp [block]
  | cons b bs =>
    simp only [block, List.mem_map, binaryWords_mem, List.cons.injEq,
      List.length_cons, Nat.succ.injEq, parity]
    constructor
    · rintro ⟨v, hv, rfl, rfl⟩
      exact ⟨hv, by cases t <;> cases parity v <;> rfl⟩
    · rintro ⟨h, hp⟩
      exact ⟨bs, h, by cases b <;> cases t <;> cases hpbs : parity bs <;> simp_all, rfl⟩

/-- A three-block parity report has the same number of realizations for
each of the eight possible report words before imposing total parity. -/
theorem three_blocks (a b c : Nat) (p q r : Bool) :
    (block a p).length * (block b q).length * (block c r).length =
      2^(a+b+c) := by
  simp only [block_count, Nat.pow_add]

theorem eight_switches (a b c : Nat) (p q r : Bool)
    (h : (a+1)+(b+1)+(c+1) = 8) :
    (block a p).length * (block b q).length * (block c r).length = 32 := by
  rw [three_blocks, show a+b+c = 5 by omega]

theorem eight_total (t : Bool) : (block 7 t).length = 128 := by
  rw [block_count]

theorem realizes_parity (n : Nat) (t : Bool) :
    ∃ w, w ∈ block n t := by
  refine ⟨(t ^^ parity (List.replicate n false)) :: List.replicate n false, ?_⟩
  exact List.mem_map.mpr ⟨_, (binaryWords_mem _ _).mpr (List.length_replicate ..), rfl⟩

/-- At any positive outside length, preserving all allowed completions
requires distinguishing the two parities and nothing finer. -/
theorem same_completions (n : Nat) (t : Bool) (x y : List Bool) :
    (∀ z : List Bool, z.length = n+1 →
      (parity (x ++ z) = t ↔ parity (y ++ z) = t)) ↔ parity x = parity y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := realizes_parity n (parity x ^^ t)
    obtain ⟨len, p⟩ := (block_mem ..).mp hz
    have g := h z len
    rw [parity_append, parity_append, p] at g
    cases hx : parity x <;> cases hy : parity y <;> cases t <;> simp_all
  · intro h z _
    rw [parity_append, parity_append, h]


/-! ## A single extra arrangement -/

/-- Keep the original parity relation and admit one specified extra pair. -/
def cell (t : Bool) (a b x y : List Bool) : Nat :=
  if (parity x ^^ parity y) = t ∨ (x = a ∧ y = b) then 1 else 0

theorem cell_extra (t : Bool) (a b : List Bool) : cell t a b a b = 1 := by
  simp [cell]

theorem cell_old (t : Bool) (a b x y : List Bool)
    (h : (parity x ^^ parity y) = t) : cell t a b x y = 1 := by
  simp [cell, h]

theorem cell_off (t : Bool) (a b x y : List Bool)
    (h : (parity x ^^ parity y) ≠ t) (g : x ≠ a ∨ y ≠ b) :
    cell t a b x y = 0 := by
  rcases g with g|g <;> simp [cell, h, g]

/-- An independently readable label is constant after admitting one record
of opposite parity. This applies to each cut with two nonempty blocks. -/
theorem extra_erases_label {α : Type} (f g : List Bool → α)
    (t : Bool) (a b : List Bool) (ha : 0 < a.length) (hb : 0 < b.length)
    (extra : (parity a ^^ parity b) ≠ t)
    (common : ∀ x y, x.length = a.length → y.length = b.length →
      cell t a b x y = 1 → f x = g y) :
    (∀ x : List Bool, x.length = a.length → f x = f a) ∧
    (∀ y : List Bool, y.length = b.length → g y = f a) := by
  have base := common a b rfl rfl (cell_extra ..)
  have left : ∀ x : List Bool, x.length = a.length → f x = f a := by
    intro x hx
    by_cases h : (parity x ^^ parity b) = t
    · exact (common x b hx rfl (cell_old _ _ _ _ _ h)).trans base.symm
    · have same : parity x = parity a := by
        cases px : parity x <;> cases pa : parity a <;> cases pb : parity b <;>
          cases t <;> simp_all
      obtain ⟨z, hz⟩ := realizes_parity (b.length-1) (parity a ^^ t)
      obtain ⟨len, p⟩ := (block_mem ..).mp hz
      have len' : z.length = b.length := by omega
      have h₁ : (parity a ^^ parity z) = t := by
        rw [p]
        cases parity a <;> cases t <;> rfl
      have h₂ : (parity x ^^ parity z) = t := by rw [same, h₁]
      exact (common x z hx len' (cell_old _ _ _ _ _ h₂)).trans
        (common a z rfl len' (cell_old _ _ _ _ _ h₁)).symm
  refine ⟨left, ?_⟩
  intro y hy
  obtain ⟨z, hz⟩ := realizes_parity (a.length-1) (t ^^ parity y)
  obtain ⟨len, p⟩ := (block_mem ..).mp hz
  have len' : z.length = a.length := by omega
  have h : (parity z ^^ parity y) = t := by
    rw [p]
    cases parity y <;> cases t <;> rfl
  exact (common z y len' hy (cell_old _ _ _ _ _ h)).symm.trans (left _ len')

/-- Each term below is a product of a row test and a column test. -/
def bit (b : Bool) := if b then 1 else 0

theorem three_rectangles (t : Bool) (a b x y : List Bool)
    (extra : (parity a ^^ parity b) ≠ t) :
    cell t a b x y =
      bit (!(parity x)) * bit (parity y == t) +
      bit (parity x) * bit (parity y != t) +
      bit (x == a) * bit (y == b) := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = b
    · subst y
      rw [cell_extra]
      cases pa : parity a <;> cases pb : parity b <;> cases t <;> simp_all [bit]
    · cases pa : parity a <;> cases py : parity y <;> cases t <;>
        simp [cell, bit, hy, pa, py]
  · cases px : parity x <;> cases py : parity y <;> cases t <;>
      simp [cell, bit, hx, px, py]

theorem other_words (a : List Bool) (ha : 2 ≤ a.length) :
    ∃ x z : List Bool, x.length = a.length ∧ z.length = a.length ∧
      x ≠ a ∧ parity x = parity a ∧ parity z ≠ parity a := by
  cases a with
  | nil => simp at ha
  | cons i is =>
    cases is with
    | nil => simp at ha
    | cons j js =>
      refine ⟨(!i) :: (!j) :: js, (!i) :: j :: js, rfl, rfl, ?_, ?_, ?_⟩
      · cases i <;> simp
      · simp only [parity]
        cases i <;> cases j <;> cases parity js <;> rfl
      · simp only [parity]
        cases i <;> cases j <;> cases parity js <;> decide

/-- Rows a,x,z and columns b,y,w exhibit [[1,0,1],[0,0,1],[1,1,0]],
a minor of determinant −1. Together with the three rectangles this
certifies the rank jump on every cut with at least two sites per side. -/
theorem unit_minor (t : Bool) (a b : List Bool)
    (ha : 2 ≤ a.length) (hb : 2 ≤ b.length) (extra : (parity a ^^ parity b) ≠ t) :
    ∃ x z y w : List Bool,
      x.length = a.length ∧ z.length = a.length ∧
      y.length = b.length ∧ w.length = b.length ∧
      [a,x,z].map (fun i => [b,y,w].map (cell t a b i)) =
        [[1,0,1],[0,0,1],[1,1,0]] := by
  obtain ⟨x,z,hx,hz,nx,px,pz⟩ := other_words a ha
  obtain ⟨y,w,hy,hw,ny,py,pw⟩ := other_words b hb
  refine ⟨x,z,y,w,hx,hz,hy,hw,?_⟩
  have row : (parity z ^^ parity b) = t := by
    cases h₁ : parity z <;> cases h₂ : parity a <;> cases h₃ : parity b <;>
      cases t <;> simp_all
  have col : (parity a ^^ parity w) = t := by
    cases h₁ : parity w <;> cases h₂ : parity a <;> cases h₃ : parity b <;>
      cases t <;> simp_all
  have last : (parity z ^^ parity w) ≠ t := by
    intro h
    exact pw (Bool.xor_right_inj.mp (h.trans row.symm))
  have nz : z ≠ a := fun e => pz (congrArg parity e)
  simp only [List.map_cons, List.map_nil]
  rw [cell_extra,
    cell_off t a b a y (by rw [py]; exact extra) (.inr ny),
    cell_old t a b a w col,
    cell_off t a b x b (by rw [px]; exact extra) (.inl nx),
    cell_off t a b x y (by rw [px,py]; exact extra) (.inl nx),
    cell_old t a b x w (by rw [px]; exact col),
    cell_old t a b z b row,
    cell_old t a b z y (by rw [py]; exact row),
    cell_off t a b z w last (.inl nz)]


/-! ## Components of finite comparisons

Each element of the domain is a complete record. Its two views are the
two ends of an edge. The connected relation below is on records, so
identical observations can have distinct realizations.
-/

section Components

variable {A B L R M N V : Type}

inductive Connected (l : A → L) (r : A → R) : A → A → Prop where
  | refl (x : A) : Connected l r x x
  | step {x y z : A} : Connected l r x y →
      (l y = l z ∨ r y = r z) → Connected l r x z

variable {l : A → L} {r : A → R} {p : B → M} {q : B → N}

theorem Connected.trans {x y z : A} (h : Connected l r x y) (g : Connected l r y z) :
    Connected l r x z := by
  induction g with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem Connected.map {x y : A} (h : Connected l r x y)
    (f : A → B)
    (left : ∀ a b, l a = l b → p (f a) = p (f b))
    (right : ∀ a b, r a = r b → q (f a) = q (f b)) :
    Connected p q (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | step _ e ih => exact .step ih (e.imp (left _ _) (right _ _))

/-- A common label has one value on each component. -/
theorem common_constant {x y : A} (h : Connected l r x y)
    (f : L → V) (g : R → V) (hf : ∀ z, f (l z) = g (r z)) :
    f (l x) = f (l y) := by
  induction h with
  | refl => rfl
  | step _ e ih =>
    apply ih.trans
    rcases e with e|e
    · exact congrArg f e
    · rw [hf, hf, e]

/-- Components of independent paired records are pairs of components. -/
theorem product_components (x x' : A) (y y' : B) :
    Connected (Prod.map l p) (Prod.map r q) (x,y) (x',y') ↔
    Connected l r x x' ∧ Connected p q y y' := by
  constructor
  · intro h
    exact ⟨h.map Prod.fst (fun _ _ e => congrArg Prod.fst e)
      (fun _ _ e => congrArg Prod.fst e),
      h.map Prod.snd (fun _ _ e => congrArg Prod.snd e)
      (fun _ _ e => congrArg Prod.snd e)⟩
  · rintro ⟨a,b⟩
    apply Connected.trans (y := (x',y))
    · exact a.map (fun z => (z,y)) (by simp [Prod.map]) (by simp [Prod.map])
    · exact b.map (fun z => (x',z)) (by simp [Prod.map]) (by simp [Prod.map])

def taggedComponent (l : A → L) (r : A → R) (p : B → M) (q : B → N) :
    Sum A B → Sum A B → Prop
  | .inl x, .inl y => Connected l r x y
  | .inr x, .inr y => Connected p q x y
  | _, _ => False

/-- A tag visible at both ends keeps the component sets disjoint. -/
theorem tagged_components (x y : Sum A B) :
    Connected (Sum.map l p) (Sum.map r q) x y ↔ taggedComponent l r p q x y := by
  constructor
  · intro h
    induction h with
    | refl => cases x <;> exact .refl _
    | @step y z _ e ih =>
      cases x <;> cases y <;> cases z <;> simp [taggedComponent, Sum.map] at e ih ⊢
      all_goals exact .step ih e
  · cases x <;> cases y <;> simp only [taggedComponent]
    · intro h
      exact h.map Sum.inl (by simp [Sum.map]) (by simp [Sum.map])
    · exact False.elim
    · exact False.elim
    · intro h
      exact h.map Sum.inr (by simp [Sum.map]) (by simp [Sum.map])

end Components


/-! ## Integer local operations as comparisons of nonnegative counts

Each pair carries two nonnegative counts. Matching orientations contribute
to the first coordinate of a product, opposing orientations to the second.
The signed quantity occurs only after comparing the two counts.
-/

abbrev Counts := Nat × Nat

def difference (x : Counts) : Int := (x.1 : Int) - x.2

def split (z : Int) : Counts := (z.toNat, (-z).toNat)

def plus (x y : Counts) : Counts := (x.1 + y.1, x.2 + y.2)

def times (x y : Counts) : Counts :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1)

theorem difference_split (z : Int) : difference (split z) = z :=
  Int.toNat_sub_toNat_neg z

theorem same_difference (x y : Counts) :
    difference x = difference y ↔ x.1 + y.2 = y.1 + x.2 := by
  unfold difference
  omega

theorem difference_plus (x y : Counts) :
    difference (plus x y) = difference x + difference y := by
  simp only [difference, plus, Int.ofNat_add]
  omega

theorem difference_times (x y : Counts) :
    difference (times x y) = difference x * difference y := by
  simp only [difference, times, Int.ofNat_add, Int.ofNat_mul, Int.mul_sub, Int.sub_mul]
  omega

section Local

variable {X I Y : Type}

/-- Evaluate one integer product by nonnegative operations. -/
theorem difference_product (sites : List I) (f : I → Int) :
    difference (sites.foldr (fun i a => times (split (f i)) a) (1,0)) =
      sites.foldr (fun i a => f i * a) 1 := by
  induction sites with
  | nil => rfl
  | cons i is ih => simp only [List.foldr_cons, difference_times, difference_split, ih]

/-- The records x specify the complete tuples. Each local coefficient
A i x y depends on the projected input and output of site i. The identity
also holds for arbitrary coefficients supplied in this form. -/
def reported (records : List X) (sites : List I)
    (T : X → Int) (A : I → X → Y → Int) (y : Y) : Counts :=
  records.foldr (fun x b => plus
    (times (split (T x)) (sites.foldr (fun i a => times (split (A i x y)) a) (1,0)))
    b) (0,0)

/-- An arbitrary finite integer sum of products is obtained from two totals.
When the coefficient tables are local, this is the linear tensor operation
in the arithmetic comparison. -/
theorem integer_operation (records : List X) (sites : List I)
    (T : X → Int) (A : I → X → Y → Int) (y : Y) :
    difference (reported records sites T A y) =
    records.foldr (fun x b => T x * (sites.foldr (fun i a => A i x y * a) 1) + b) 0 := by
  unfold reported
  induction records with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, difference_plus, difference_times, difference_split,
      difference_product sites (fun i => A i x y), ih]

end Local

/-- Entries use the common unit 2^(−b). Differences by whole groups
of 2^q then correspond to agreement of the numerators modulo 2^(b+q). -/
theorem common_grid (b q : Nat) (m n : Int) :
    m % 2^(b+q) = n % 2^(b+q) ↔ ∃ z : Int, m - n = 2^b * (2^q * z) := by
  have pow : (2 : Int)^(b+q) = 2^b * 2^q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ _ q, Int.mul_assoc]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, pow]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z, h.trans (Int.mul_assoc ..)⟩
  · rintro ⟨z,h⟩
    exact ⟨z,h.trans (Int.mul_assoc ..).symm⟩

end R2DATG.Counting
