import Std

/-!
# Addendum 266. Agreement of the bond ends at a site

The mismatch is an integer. The modulus result works at arbitrary valency.
We specialize to six slots for the cubic lattice and glue the slots to their
common site bit. All finite sums below are actual list sums.
-/

namespace R2D.Filter

/-- The number of marked bond ends minus the number required by the site. -/
def mismatch (s : Bool) (xs : List Bool) : Int :=
  (xs.count true : Int) - (if s then (xs.length : Int) else 0)

theorem mismatch_bound (s : Bool) (xs : List Bool) :
    (mismatch s xs).natAbs ≤ xs.length := by
  have h : xs.count true ≤ xs.length := List.count_le_length
  cases s <;> simp [mismatch] <;> omega

/-- A zero mismatch identifies the complete word, not just its total. -/
theorem mismatch_eq_zero (s : Bool) (xs : List Bool) :
    mismatch s xs = 0 ↔ xs = List.replicate xs.length s := by
  constructor
  · intro h
    apply List.eq_replicate_of_mem
    intro b hb
    cases s with
    | false =>
      have h0 : xs.count true = 0 := by simp [mismatch] at h; omega
      cases b with
      | false => rfl
      | true => exact False.elim ((List.count_eq_zero.mp h0) hb)
    | true =>
      have h1 : xs.count true = xs.length := by
        simp [mismatch] at h
        omega
      exact (List.count_eq_length.mp h1 b hb).symm
  · intro h
    have hc := congrArg (List.count true) h
    cases s <;> simp [List.count_replicate] at hc <;> simp [mismatch, hc]

/-- Any modulus above the valency detects exactly the compatible rows. -/
theorem filter_large (s : Bool) (xs : List Bool) (q : Nat) (hq : xs.length < q) :
    mismatch s xs % (q : Int) = 0 ↔ xs = List.replicate xs.length s := by
  rw [← mismatch_eq_zero]
  constructor
  · intro h
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_of_emod_eq_zero h)
    have b := mismatch_bound s xs
    omega
  · intro h
    simp [h]

/-- Below the threshold a site marked zero can have q incompatible marked
ends that pass the modulus-q agreement test. -/
theorem false_positive (d q : Nat) (pos : 0 < q) (small : q ≤ d) :
    ∃ xs : List Bool, xs.length = d ∧ mismatch false xs % (q : Int) = 0 ∧
      xs ≠ List.replicate d false := by
  let xs := List.replicate q true ++ List.replicate (d-q) false
  have len : xs.length = d := by simp [xs]; omega
  have bad : mismatch false xs = (q : Int) := by
    simp [xs, mismatch, List.count_append, List.count_replicate]
  refine ⟨xs, len, by rw [bad, Int.emod_self], ?_⟩
  intro e
  have h : mismatch false xs = 0 := (mismatch_eq_zero _ _).mpr (by rw [len, e])
  omega

def ExactModulus (d q : Nat) : Prop :=
  ∀ (s : Bool) (xs : List Bool), xs.length = d →
    (mismatch s xs % (q : Int) = 0 ↔ xs = List.replicate d s)

theorem exact_modulus_iff (d q : Nat) (pos : 0 < q) :
    ExactModulus d q ↔ d < q := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hle
    obtain ⟨xs, len, he, hn⟩ := false_positive d q pos (by omega)
    exact hn ((h false xs len).mp he)
  · intro h s xs len
    have t := filter_large s xs q (by omega)
    rwa [len] at t

theorem least_seven : ExactModulus 6 7 ∧
    ∀ q : Nat, 0 < q → q ≤ 6 → ¬ ExactModulus 6 q := by
  constructor
  · exact (exact_modulus_iff 6 7 (by decide)).mpr (by decide)
  · intro q pos small
    rw [exact_modulus_iff _ _ pos]
    omega

/-- Numerator of the six-slot Euler projector evaluated on an exponent r. -/
def eulerNumerator (r : Int) : Int :=
  ([1, 2, 3, 4, 5, 6] : List Int).map (fun j => j*j - r*r) |>.foldr (· * ·) 1

theorem euler_on_range (r : Int) (h : r.natAbs ≤ 6) :
    eulerNumerator r = if r = 0 then 518400 else 0 := by
  have t : ∀ i : Fin 13, eulerNumerator ((i.val : Int) - 6) =
      if (i.val : Int) - 6 = 0 then 518400 else 0 := by decide
  have b := t ⟨(r+6).toNat, by omega⟩
  have e : (((r+6).toNat : Nat) : Int) - 6 = r := by omega
  simp only [e] at b
  exact b

theorem euler_filter (s : Bool) (xs : List Bool) (h : xs.length = 6) :
    eulerNumerator (mismatch s xs) =
      if xs = List.replicate 6 s then 518400 else 0 := by
  rw [euler_on_range _ (by have := mismatch_bound s xs; omega)]
  simp only [mismatch_eq_zero, h]


/-- A six-slot row at one vertex. -/
abbrev Row := {xs : List Bool // xs.length = 6}

def repeatBit (s : Bool) : Row := ⟨List.replicate 6 s, by simp⟩

variable {V : Type}

/-- The unique assignment giving each bond end its own site's value. -/
def joined (s : V → Bool) (v : V) : Row := repeatBit (s v)

def passAll (vertices : List V) (s : V → Bool) (x : V → Row) : Bool :=
  vertices.all (fun v => decide (mismatch (s v) (x v).val % 7 = 0))

theorem passAll_iff (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (s : V → Bool) (x : V → Row) :
    passAll vertices s x = true ↔ x = joined s := by
  rw [passAll, List.all_eq_true]
  constructor
  · intro h
    funext v
    apply Subtype.ext
    apply (least_seven.1 (s v) (x v).val (x v).property).mp
    simpa using h v (covers v)
  · intro e v _
    subst x
    apply decide_eq_true
    exact (least_seven.1 (s v) (joined s v).val (joined s v).property).mpr rfl

private theorem selectOne {A : Type} (p : A → Bool) (a : A)
    (hp : ∀ x, p x = true ↔ x = a) (L : List A) (unique : L.Nodup) (mem : a ∈ L) :
    L.filter p = [a] := by
  induction L with
  | nil => simp at mem
  | cons x rest ih =>
    rw [List.nodup_cons] at unique
    rw [List.filter_cons]
    split
    · next hx =>
      have ex := (hp x).mp hx
      subst x
      have hn : rest.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz hpz
        rw [(hp z).mp hpz] at hz
        exact unique.1 hz
      rw [hn]
    · next hx =>
      apply ih unique.2
      exact (List.mem_cons.mp mem).resolve_left (Ne.symm (fun h => hx ((hp x).mpr h)))

/-- Given any enumeration without repeated split-label records that includes
the joined row, precisely that one row survives. The interior labels may be
arbitrarily complicated and do not have to factor over sites. -/
theorem unique_survivor (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (s : V → Bool) (rows : List (V → Row)) (unique : rows.Nodup)
    (present : joined s ∈ rows) :
    rows.filter (passAll vertices s) = [joined s] :=
  selectOne _ _ (passAll_iff vertices covers s) rows unique present

def splitPartition (vertices : List V) (sites : List (V → Bool))
    (rows : List (V → Row)) (wt : (V → Bool) → (V → Row) → Nat) : Nat :=
  (sites.map (fun s => ((rows.filter (passAll vertices s)).map (wt s)).sum)).sum

/-- Count the compatible split assignments for each site assignment, then
sum. There is no extra multiplicity from the six copies of a site's bit. -/
theorem partition_collapse (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (sites : List (V → Bool)) (rows : List (V → Row)) (unique : rows.Nodup)
    (present : ∀ s ∈ sites, joined s ∈ rows)
    (wt : (V → Bool) → (V → Row) → Nat) :
    splitPartition vertices sites rows wt =
      (sites.map (fun s => wt s (joined s))).sum := by
  unfold splitPartition
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp [unique_survivor vertices covers s rows unique (present s hs)]

/-- A bond specifies one end-slot at each of two vertices. -/
abbrev Bond (V : Type) := (V × Fin 6) × (V × Fin 6)

def slot (x : V → Row) (p : V × Fin 6) : Bool :=
  (x p.1).val[p.2.val]'(by rw [(x p.1).property]; exact p.2.isLt)

theorem slot_joined (s : V → Bool) (p : V × Fin 6) :
    slot (joined s) p = s p.1 := by
  simp only [slot, joined, repeatBit, List.getElem_replicate]

def marked (vertices : List V) (s : V → Bool) : Nat :=
  (vertices.map s).count true

def internal (bonds : List (Bond V)) (s : V → Bool) : Nat :=
  (bonds.map (fun e => s e.1.1 && s e.2.1)).count true

def splitWeight (a b : Nat) (vertices : List V) (bonds : List (Bond V))
    (s : V → Bool) (x : V → Row) : Nat :=
  a ^ marked vertices s *
    b ^ ((bonds.map (fun e => slot x e.1 && slot x e.2)).count true)

/-- The finite integer-weight partition identity. All vertices must be tested.
The usual cubic instance enumerates each vertex, bond and site assignment
exactly once, and the bond slots exhaust the six ends at each site. -/
theorem bond_partition (a b : Nat) (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (bonds : List (Bond V)) (sites : List (V → Bool))
    (rows : List (V → Row)) (unique : rows.Nodup)
    (present : ∀ s ∈ sites, joined s ∈ rows) :
    splitPartition vertices sites rows (splitWeight a b vertices bonds) =
      (sites.map (fun s => a ^ marked vertices s * b ^ internal bonds s)).sum := by
  rw [partition_collapse vertices covers sites rows unique present]
  simp only [splitWeight, slot_joined, internal]


/-!
## Unnormalized cyclic sum

Only elementary operations are required. The hypotheses below are the
indicated laws of a field and the assumption of a primitive q-th root,
written as its integer-indexed powers. No analytic construction of complex
numbers or roots is used.
-/

section Phases

variable {K : Type} [Add K] [Mul K] [Zero K] [OfNat K 1]

/-- The relevant laws for z(r) = ζ^r with ζ of order q. -/
structure PhaseLaws (z : Int → K) (q : Nat) : Prop where
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_cancel : ∀ a b c : K, a + c = b + c → a = b
  mul_add : ∀ a b c : K, a * (b + c) = a*b + a*c
  mul_zero : ∀ a : K, a * 0 = 0
  one_mul : ∀ a : K, 1 * a = a
  mul_cancel : ∀ a b c : K, c ≠ 0 → a*c = b*c → a = b
  power_add : ∀ i j : Int, z (i+j) = z i * z j
  order : ∀ i : Int, z i = 1 ↔ i % (q : Int) = 0

def phaseSum (z : Int → K) (r : Int) : Nat → K
  | 0 => 0
  | n+1 => phaseSum z r n + z ((n : Int)*r)

def unitSum (K : Type) [Add K] [Zero K] [OfNat K 1] : Nat → K
  | 0 => 0
  | n+1 => unitSum K n + 1

variable {z : Int → K} {q : Nat}

theorem telescope (laws : PhaseLaws z q) (r : Int) (n : Nat) :
    z r * phaseSum z r n + 1 = phaseSum z r n + z ((n : Int)*r) := by
  induction n with
  | zero =>
    have h0 : z 0 = 1 := (laws.order 0).mpr (by simp)
    simp only [phaseSum, laws.mul_zero, Int.ofNat_zero, Int.zero_mul, h0]
  | succ n ih =>
    have he : r + (n : Int)*r = ((Nat.succ n : Nat) : Int)*r := by
      rw [Int.ofNat_succ, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [phaseSum, laws.mul_add, laws.add_assoc, laws.add_comm (_ * _) 1,
        ← laws.add_assoc, ih, ← laws.power_add, he]

theorem phase_sum (laws : PhaseLaws z q) (r : Int) :
    phaseSum z r q = if r % (q : Int) = 0 then unitSum K q else 0 := by
  split
  · next h =>
    have hall : ∀ n : Nat, phaseSum z r n = unitSum K n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hw : z ((n : Int)*r) = 1 := by
          apply (laws.order _).mpr
          rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]
        rw [phaseSum, unitSum, ih, hw]
    exact hall q
  · next h =>
    have ht := telescope laws r q
    have he : z ((q : Int)*r) = 1 := by
      apply (laws.order _).mpr
      rw [Int.mul_emod, Int.emod_self, Int.zero_mul, Int.zero_emod]
    rw [he] at ht
    have eq := laws.add_cancel _ _ _ ht
    by_cases h0 : phaseSum z r q = 0
    · exact h0
    · have e : z r = 1 := laws.mul_cancel _ _ _ h0 (eq.trans (laws.one_mul _).symm)
      exact False.elim (h ((laws.order r).mp e))

/-- Clearing the denominator 7 gives the exact root-of-unity test for six
incident bits. In characteristic zero the right side is seven or zero. -/
theorem seven_phase_gluing (laws : PhaseLaws z 7) (s : Bool) (xs : List Bool)
    (len : xs.length = 6) :
    phaseSum z (mismatch s xs) 7 =
      if xs = List.replicate 6 s then unitSum K 7 else 0 := by
  rw [phase_sum laws]
  have iff := least_seven.1 s xs len
  split
  · next h => exact (if_pos (iff.mp h)).symm
  · next h => exact (if_neg (fun e => h (iff.mpr e))).symm

end Phases

end R2D.Filter
