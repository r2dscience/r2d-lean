import Mathlib.Algebra.Order.BigOperators.Group.Finset
import R2DPartI.Inherited
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# Relative multiplicity, integer multiplicity and successive distinctions

The attained answers to all tests through stage n form a finite set L n.
The projection p n goes from the longer joint record to the shorter one.
It is a comparison map, with no causal direction. Its surjectivity says
every shorter answer still has a representative. An actual enlargement
of the classification occurs exactly when p n is not injective.

The integer weights considered here count a common supply of units
across this family of possible records. Such weights are a condition on
the family, distinct from a count of native realizations at each stage.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.ConservedSplits
open R2D.PartI R2D.PartI.Inherited

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem sum_push (f : X → Y) (u : X → ℕ) :
    ∑ y, push f u y = ∑ x, u x := by
  unfold push
  rw [Finset.sum_comm]
  simp

omit [Fintype Y] in
theorem positive_push (f : X → Y) (onto : Function.Surjective f) (u : X → ℕ)
    (pos : ∀ x, 0 < u x) (y : Y) : 0 < push f u y := by
  obtain ⟨x,e⟩ := onto y
  apply Finset.sum_pos'
  · exact fun _ _ => Nat.zero_le _
  · exact ⟨x,Finset.mem_univ _,by rw [if_pos e]; exact pos x⟩

omit [Fintype Y] in
theorem unit_push (f : X → Y) (bij : Function.Bijective f) (y : Y) :
    push f (fun _ => 1) y = 1 := by
  obtain ⟨x,h⟩ := bij.2 y
  rw [push_one, fiberCount, Fintype.card_eq_one_iff]
  exact ⟨⟨x,h⟩,fun z => Subtype.ext (bij.1 (z.property.trans h.symm))⟩

/-- Under unit counting, preservation of the relative size of every
old class forces each strict split to at least double the number of
attained classes. The hypothesis includes all old singleton tests. -/
theorem double_or_more (f : X → Y) (onto : Function.Surjective f)
    (ratios : Preserves f id) (split : ¬ Function.Injective f) :
    2 * Fintype.card Y ≤ Fintype.card X := by
  obtain ⟨a,u⟩ := (singleton_iff f).mp ratios
  have card : Fintype.card X = a * Fintype.card Y := by
    rw [partition_count f]
    simp [u,mul_comm]
  have h : 2 ≤ a := by
    by_contra small
    have le : Fintype.card X ≤ Fintype.card Y := by
      rw [card]
      simpa using Nat.mul_le_mul_right (Fintype.card Y) (show a ≤ 1 by omega)
    exact split ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨onto,le.antisymm (Fintype.card_le_of_surjective f onto)⟩).1
  rw [card]
  exact Nat.mul_le_mul_right _ h

variable {L : ℕ → Type} [∀ n, Fintype (L n)] (p : (n : ℕ) → L (n+1) → L n)

def Settles : Prop := ∃ N, ∀ n ≥ N, Function.Injective (p n)

def Conserved : Prop :=
  ∃ w : (n : ℕ) → L n → ℕ, (∀ n x, 0 < w n x) ∧
    ∀ n, push (p n) (w (n+1)) = w n

/-- A conserved positive integer count bounds the number of distinct
answers at every stage, irrespective of the number of steps. -/
theorem bound (w : (n : ℕ) → L n → ℕ) (pos : ∀ n x, 0 < w n x)
    (keep : ∀ n, push (p n) (w (n+1)) = w n) (n : ℕ) :
    Fintype.card (L n) ≤ ∑ x, w 0 x := by
  have stable (i : ℕ) : ∑ x, w i x = ∑ x, w 0 x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← sum_push (p i) (w (i+1)),keep i,ih]
  rw [← stable n]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : L n => 1) (g := w n) (fun i _ => pos n i)

variable (onto : ∀ n, Function.Surjective (p n))
include onto

/-- Each strict split requires at least one additional attained class. -/
theorem growth (n : ℕ) (h : ¬ Function.Injective (p n)) :
    Fintype.card (L n) < Fintype.card (L (n+1)) :=
  lt_of_le_of_ne (Fintype.card_le_of_surjective _ (onto n)) fun e =>
    h ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto n,e.symm⟩).1

/-- The number of stages at which a split occurs is at most the initial
integer total less the initial number of classes. The stages need not
be consecutive. -/
theorem split_bound (w : (n : ℕ) → L n → ℕ) (pos : ∀ n x, 0 < w n x)
    (keep : ∀ n, push (p n) (w (n+1)) = w n) (n : ℕ) :
    Fintype.card (L 0) +
      ((Finset.range n).filter (fun i => ¬ Function.Injective (p i))).card ≤
        ∑ x, w 0 x := by
  refine le_trans ?_ (bound p w pos keep n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · rename_i h
      rw [Finset.card_insert_of_not_mem (by simp)]
      have g := growth p onto n h
      omega
    · exact ih.trans (Fintype.card_le_of_surjective _ (onto n))

/-- A bounded nondecreasing integer sequence of attained counts
reaches its largest value. -/
theorem settles_of_bound (K : ℕ) (h : ∀ n, Fintype.card (L n) ≤ K) : Settles p := by
  let S := (Finset.range (K+1)).filter (fun i => ∃ n, Fintype.card (L n) = i)
  have mem (n : ℕ) : Fintype.card (L n) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h n)),n,rfl⟩
  have ne : S.Nonempty := ⟨_,mem 0⟩
  obtain ⟨N,e⟩ := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have mono : Monotone (fun n => Fintype.card (L n)) :=
    monotone_nat_of_le_succ fun n => Fintype.card_le_of_surjective _ (onto n)
  refine ⟨N,fun n hn => ?_⟩
  by_contra k
  have hi := Finset.le_max' S _ (mem (n+1))
  rw [← e] at hi
  exact not_le.mpr (growth p onto n k) (hi.trans (mono hn))

/-- If all later projections are bijections, unit weights suffice there.
At earlier levels count precisely their extensions to that stage. -/
theorem weights (N : ℕ) (h : ∀ n ≥ N, Function.Injective (p n)) : Conserved p := by
  induction N generalizing L with
  | zero =>
    exact ⟨fun _ _ => 1,fun _ _ => Nat.zero_lt_one,
      fun n => funext (unit_push (p n) ⟨h n (Nat.zero_le _),onto n⟩)⟩
  | succ N ih =>
    obtain ⟨v,pos,keep⟩ := ih (L := fun n => L (n+1)) (fun n => p (n+1))
      (fun n => onto (n+1)) (fun n hn => h (n+1) (Nat.succ_le_succ hn))
    let w : (n : ℕ) → L n → ℕ
      | 0 => push (p 0) (v 0)
      | n+1 => v n
    refine ⟨w,?_,?_⟩
    · intro n
      cases n with
      | zero => exact positive_push (p 0) (onto 0) _ (pos 0)
      | succ n => exact pos n
    · intro n
      cases n with
      | zero => rfl
      | succ n => exact keep n

theorem conserved_iff : Conserved p ↔ Settles p := by
  constructor
  · rintro ⟨w,pos,h⟩
    exact settles_of_bound p onto _ (bound p w pos h)
  · rintro ⟨N,h⟩
    exact weights p onto N h

/-- In the unit-count setting, a split at each of the first n stages
with all relative counts preserved requires at least exponential growth. -/
theorem exponential (n : ℕ) (ratios : ∀ i < n, Preserves (p i) id)
    (split : ∀ i < n, ¬ Function.Injective (p i)) :
    2 ^ n * Fintype.card (L 0) ≤ Fintype.card (L n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 2 (ih (fun i h => ratios i (by omega))
      (fun i h => split i (by omega))))
      (double_or_more _ (onto n) (ratios n (by omega)) (split n (by omega)))

omit onto in
/-- Every old relative multiplicity is preserved in the following
sequence. Each old pattern admits two equally weighted extensions. -/
abbrev Word (n : ℕ) := Fin n → Bool

def drop (n : ℕ) (w : Word (n+1)) : Word n := fun i => w i.castSucc

def extensions {n : ℕ} (x : Word n) : Bool ≃ {w : Word (n+1) // drop n w = x} where
  toFun b := ⟨Fin.snoc x b,funext fun i => Fin.snoc_castSucc _ _ _⟩
  invFun w := w.val (Fin.last n)
  left_inv b := Fin.snoc_last (α := fun _ => Bool) b x
  right_inv w := by
    apply Subtype.ext
    rcases w with ⟨u,rfl⟩
    exact Fin.snoc_init_self (α := fun _ => Bool) u

omit onto in
theorem double (n : ℕ) (x : Word n) : fiberCount (drop n) x = 2 := by
  unfold fiberCount
  apply Eq.trans _ Fintype.card_bool
  refine @Fintype.card_congr _ _ ?_ ?_ (extensions x).symm

omit onto in
theorem relative (n : ℕ) {T : Type} (read : Word n → T) :
    Preserves (drop n) read ∧
      ∀ i, fiberCount (read ∘ drop n) i = 2 * fiberCount read i :=
  ⟨common_preserves _ _ (double n),common_count _ _ (double n)⟩

omit onto in
theorem always_split (n : ℕ) : Function.Surjective (drop n) ∧ ¬ Function.Injective (drop n) := by
  refine ⟨fun x => ⟨_,(extensions x false).property⟩,?_⟩
  intro h
  let e := extensions (n := n) (fun _ => false)
  exact Bool.false_ne_true (e.injective (Subtype.ext (h
    ((e false).property.trans (e true).property.symm))))

omit onto in
theorem word_count (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word,Fintype.card_fun]

omit onto in
/-- Every finite horizon has a consistent positive integer weighting.
Its initial total grows with the chosen horizon. -/
theorem finite_weights (N : ℕ) :
    ∃ w : (n : ℕ) → Word n → ℕ, (∀ n x, 0 < w n x) ∧
      (∀ n < N, push (drop n) (w (n+1)) = w n) ∧
      ∑ x, w 0 x = 2^N := by
  refine ⟨fun n _ => 2^(N-n),fun _ _ => Nat.pow_pos (by decide),?_,?_⟩
  · intro n hn
    funext x
    have e : N - n = (N - (n+1)) + 1 := by omega
    have k := double n x
    rw [← push_one] at k
    let m := 2^(N-(n+1))
    change push (drop n) (fun _ => m) x = 2^(N-n)
    rw [e,pow_succ]
    change push (drop n) (fun _ => m) x = m * 2
    rw [← k]
    unfold push
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp)
  · simp [word_count]

omit onto in
theorem no_conserved : ¬ Conserved drop := by
  rw [conserved_iff drop (fun n => (always_split n).1)]
  rintro ⟨N,h⟩
  exact (always_split N).2 (h N le_rfl)

end R2D.Proofs.ConservedSplits
