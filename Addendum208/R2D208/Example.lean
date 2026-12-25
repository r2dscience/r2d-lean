import R2D208.Cuts
import R2D208.Binomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two admissions with identical counts on all sets of up to three shells

A Boolean sign is true for a positive comparison. The signs may come from
any pair functions that change sign when either member is reversed. This
permits unequal label counts and does not require uniform probabilities. -/

namespace R2D208.Example
open Finset Function R2D208.Cuts
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Site := Fin 6
variable {X : Site → Type*}

def Active (A : Tuple X → Bool) (i : Site) :=
  ∃ r : X i → X i, Involutive r ∧ ∀ x, A (update x i (r (x i))) = !A x

def Free (A : Tuple X → Bool) (i : Site) :=
  ∀ (x : Tuple X) (a : X i), A (update x i a) = A x

theorem half_on {A : Tuple X → Bool} {i : Site} (ha : Active A i)
    (s : Finset (Tuple X)) (hs : ∀ x ∈ s, ∀ a : X i, update x i a ∈ s) :
    2 * (s.filter (fun x => A x)).card = s.card := by
  obtain ⟨r,hr,hrev⟩ := ha
  let g := fun x : Tuple X => update x i (r (x i))
  have hi : Involutive g := by
    intro x
    simp only [g,update_self,hr _,update_idem,update_eq_self]
  have he : (s.filter (fun x => A x)).card = (s.filter (fun x => ¬ A x)).card := by
    apply card_nbij' g g
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs _ hx _, by simp [g,hrev,he]⟩
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs _ hx _, by simp [g,hrev,Bool.not_eq_true _ ▸ he]⟩
    · exact fun x _ => hi x
    · exact fun x _ => hi x
  have ht := filter_card_add_filter_neg_card_eq_card (s := s) (fun x => A x)
  rwa [← he, ← two_mul] at ht

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

def admitted (A : Tuple X → Bool) : Finset (Tuple X) := univ.filter (fun x => A x)

omit [∀ i, Nonempty (X i)] in
theorem active_half {A : Tuple X → Bool} {i : Site} (ha : Active A i) :
    2 * (admitted A).card = (univ : Finset (Tuple X)).card :=
  half_on ha univ fun _ _ _ => mem_univ _

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem repair {A : Tuple X → Bool} {i : Site} (ha : Active A i) (x : Tuple X) :
    ∃ a : X i, A (update x i a) = true := by
  obtain ⟨r,_,hr⟩ := ha
  cases e : A x with
  | true => exact ⟨x i, by simpa only [update_eq_self] using e⟩
  | false => exact ⟨r (x i), by simp [hr,e]⟩

theorem admitted_nonempty {A : Tuple X → Bool} {i : Site} (ha : Active A i) :
    (admitted A).Nonempty := by
  let x : Tuple X := fun j => Classical.choice (inferInstance : Nonempty (X j))
  obtain ⟨a,he⟩ := repair ha x
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩⟩

omit [∀ i, Nonempty (X i)] in
theorem active_W {A : Tuple X → Bool} {i : Site} (ha : Active A i) :
    W (admitted A) i = W (univ : Finset (Tuple X)) i := by
  apply W_eq_of_repair _ (subset_univ _)
  intro x _
  obtain ⟨a,he⟩ := repair ha x
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩⟩

theorem active_fraction {A : Tuple X → Bool} {i : Site} (ha : Active A i) :
    fraction (admitted A) i = 1/2 := by
  have hu := (card_eq_iff (univ : Finset (Tuple X)) i).mpr fun _ _ _ => mem_univ _
  have hm : 2 * (admitted A).card = n X i * W (admitted A) i := by
    rw [active_half ha,active_W ha,hu]
  have hp : (0:ℝ) < ((admitted A).card : ℝ) :=
    by exact_mod_cast card_pos.mpr (admitted_nonempty ha)
  unfold fraction
  rw [← Nat.cast_mul, ← hm]
  push_cast
  field_simp
  ring

omit [∀ i, Nonempty (X i)] in
theorem free_fraction {A : Tuple X → Bool} {i : Site} (h : (admitted A).Nonempty)
    (hf : Free A i) : fraction (admitted A) i = 1 := by
  apply (fraction_one h i).mpr
  apply (card_eq_iff _ i).mpr
  intro x hx a
  exact mem_filter.mpr ⟨mem_univ _, by rw [hf]; exact (mem_filter.mp hx).2⟩

def matching (T : Finset Site) (x : Tuple X) : Finset (Tuple X) :=
  univ.filter (fun y => ∀ i ∈ T, y i = x i)

def count (A : Tuple X → Bool) (T : Finset Site) (x : Tuple X) :=
  ((matching T x).filter fun y => A y).card

omit [∀ i, Nonempty (X i)] in
theorem marginal {A : Tuple X → Bool} {i : Site} (ha : Active A i)
    {T : Finset Site} (hi : i ∉ T) (x : Tuple X) :
    2 * count A T x = (matching T x).card := by
  apply half_on ha
  intro y hy a
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j hj
  rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  exact (mem_filter.mp hy).2 j hj

structure Pair (L R : Type*) where
  cmp : L → R → Bool
  left : L → L
  right : R → R
  il : Involutive left
  ir : Involutive right
  sl : ∀ x y, cmp (left x) y = !cmp x y
  sr : ∀ x y, cmp x (right y) = !cmp x y

variable (p : Pair (X 0) (X 1)) (q : Pair (X 2) (X 3)) (r : Pair (X 4) (X 5))

def six (x : Tuple X) : Bool :=
  p.cmp (x 0) (x 1) ^^ q.cmp (x 2) (x 3) ^^ r.cmp (x 4) (x 5)

def four (x : Tuple X) : Bool :=
  !(p.cmp (x 0) (x 1) ^^ r.cmp (x 4) (x 5))

def support : Finset Site := {0,1,4,5}

section Signs
omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

theorem six_active (i : Site) : Active (six (X:=X) p q r) i := by
  fin_cases i
  case' «0» => refine ⟨p.left,p.il,fun x => ?_⟩
  case' «1» => refine ⟨p.right,p.ir,fun x => ?_⟩
  case' «2» => refine ⟨q.left,q.il,fun x => ?_⟩
  case' «3» => refine ⟨q.right,q.ir,fun x => ?_⟩
  case' «4» => refine ⟨r.left,r.il,fun x => ?_⟩
  case' «5» => refine ⟨r.right,r.ir,fun x => ?_⟩
  all_goals
    simp [six, update_apply, p.sl,p.sr,q.sl,q.sr,r.sl,r.sr, Bool.not_xor, Bool.xor_not]

theorem four_active (i : Site) (hi : i ∈ support) :
    Active (four (X:=X) p r) i := by
  fin_cases i
  case' «0» => refine ⟨p.left,p.il,fun x => ?_⟩
  case' «1» => refine ⟨p.right,p.ir,fun x => ?_⟩
  case «2» => exact (by decide : (2:Site) ∉ support) hi |>.elim
  case «3» => exact (by decide : (3:Site) ∉ support) hi |>.elim
  case' «4» => refine ⟨r.left,r.il,fun x => ?_⟩
  case' «5» => refine ⟨r.right,r.ir,fun x => ?_⟩
  all_goals
    simp [four, update_apply,p.sl,p.sr,r.sl,r.sr,Bool.not_xor,Bool.xor_not]

theorem four_free (i : Site) (hi : i ∉ support) :
    Free (four (X:=X) p r) i := by
  intro x a
  have h (j : Site) (hj : j ∈ support) : update x i a j = x j :=
    update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
  simp only [four,h 0 (by decide),h 1 (by decide),h 4 (by decide),h 5 (by decide)]

end Signs

omit [∀ i, Nonempty (X i)] in
theorem same_counts (T : Finset Site) (ht : T.card ≤ 3) (x : Tuple X) :
    count (six p q r) T x = count (four p r) T x := by
  have ha : ¬ support ⊆ T := by
    intro h
    have le : support.card ≤ 3 := (card_le_card h).trans ht
    exact (by decide : ¬ support.card ≤ 3) le
  obtain ⟨i,hi,hn⟩ := not_subset.mp ha
  exact Nat.mul_left_cancel (by decide : 0 < 2)
    ((marginal (six_active p q r i) hn x).trans (marginal (four_active p r i hi) hn x).symm)

theorem fractions (i : Site) :
    fraction (admitted (six (X:=X) p q r)) i = 1/2 ∧
      fraction (admitted (four (X:=X) p r)) i = (if i ∈ support then 1/2 else 1) := by
  refine ⟨active_fraction (six_active p q r i),?_⟩
  split
  · exact active_fraction (four_active p r i ‹_›)
  · exact free_fraction (admitted_nonempty (four_active p r 0 (by decide))) (four_free p r i ‹_›)

theorem contrast :
    (∃ b : ℝ, 0 < b ∧ ∀ i, K (admitted (six (X:=X) p q r)) i = b * n X i) ∧
    ¬(∃ b : ℝ, 0 < b ∧ ∀ i, K (admitted (four (X:=X) p r)) i = b * n X i) := by
  have h₆ := admitted_nonempty (six_active p q r 0)
  have h₄ := admitted_nonempty (four_active p r 0 (by decide))
  rw [one_calibration h₆,one_calibration h₄]
  constructor
  · intro i j
    rw [(fractions p q r i).1,(fractions p q r j).1]
  · intro he
    have ht := he 0 2
    rw [(fractions p q r 0).2,(fractions p q r 2).2,if_pos (by decide),
      if_neg (by decide)] at ht
    norm_num at ht

section Native
open R2D208.Binomial

/-- An actual shell with a strictly positive threshold and a finite upper cut. -/
structure Layer where
  m : ℕ
  j : ℕ
  hj : 0 < j
  hm : j < m

abbrev Label (L : Layer) := ↥(shell L.m L.j)

instance (L : Layer) : Nonempty (Label L) := ⟨⟨_,representative L.hm⟩⟩

def swapLabel {L : Layer} (u : Label L) : Label L :=
  ⟨reverse u.val,reverse_mem.mpr u.property⟩

theorem swap_twice (L : Layer) : Involutive (swapLabel (L:=L)) :=
  fun u => Subtype.ext (reverse_twice u.val)

def leading (u : Triple) : ℤ :=
  if u.1 ≠ 0 then u.1 else if u.2.1 ≠ 0 then u.2.1 else u.2.2

theorem leading_ne {L : Layer} (u : Label L) : leading u.val ≠ 0 := by
  intro h
  apply reverse_free L.hj L.hm u.property
  unfold leading at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals simp only [reverse]; split_ifs at h <;> omega

theorem leading_swap (u : Triple) : leading (reverse u) = -leading u := by
  simp [leading,reverse,apply_ite Neg.neg]

def dotZ (u v : Triple) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def signedValue (u v : Triple) : ℤ :=
  if dotZ u v = 0 then leading u * leading v else dotZ u v

theorem signed_ne {L M : Layer} (u : Label L) (v : Label M) :
    signedValue u.val v.val ≠ 0 := by
  unfold signedValue
  split
  · exact mul_ne_zero (leading_ne u) (leading_ne v)
  · assumption

theorem signed_left (u v : Triple) : signedValue (reverse u) v = -signedValue u v := by
  have he : dotZ (reverse u) v = -dotZ u v := by unfold dotZ reverse; ring
  simp [signedValue, he,leading_swap,apply_ite Neg.neg]

theorem signed_right (u v : Triple) : signedValue u (reverse v) = -signedValue u v := by
  have he : dotZ u (reverse v) = -dotZ u v := by unfold dotZ reverse; ring
  simp [signedValue, he,leading_swap,apply_ite Neg.neg]

theorem flip_decision {d : ℤ} (hd : d ≠ 0) : decide (0 < -d) = !decide (0 < d) := by
  rcases lt_or_gt_of_ne hd with h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,not_lt.mpr h.le]

def pair (L M : Layer) : Pair (Label L) (Label M) where
  cmp := fun u v => decide (0 < signedValue u.val v.val)
  left := swapLabel
  right := swapLabel
  il := swap_twice L
  ir := swap_twice M
  sl := fun u v => by
    simp only [swapLabel,signed_left,flip_decision (signed_ne u v)]
  sr := fun u v => by
    simp only [swapLabel,signed_right,flip_decision (signed_ne u v)]

theorem counterexample (L : Site → Layer) :
    ∃ A B : Tuple (fun i => Label (L i)) → Bool,
      (∀ T : Finset Site, T.card ≤ 3 → ∀ x, count A T x = count B T x) ∧
      (∀ i, fraction (admitted A) i = 1/2 ∧
        fraction (admitted B) i = (if i ∈ support then 1/2 else 1)) := by
  let a := pair (L 0) (L 1)
  let b := pair (L 2) (L 3)
  let c := pair (L 4) (L 5)
  let Y := fun i => Label (L i)
  exact ⟨six (X:=Y) a b c, four (X:=Y) a c,
    same_counts (X:=Y) a b c,fractions (X:=Y) a b c⟩

end Native
end
end R2D208.Example
