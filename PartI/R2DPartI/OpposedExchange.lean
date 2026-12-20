import R2DPartI.BackgroundChoice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# P3 and P5 from a single directed exchange

The enclosure independently admits occurrences on two sides. An occurrence
has a tag and two binary peers. Tags allow repeated occurrences of a given
assignment. A comparison marks one head in the first central peer and one
tail in the second, and exchanges those two classifications. This is a
bijection on marked comparisons before any restriction. It is not a
trajectory of individual objects.

Assume that all such exchanges of admitted central occurrences are admitted
on the opposed side. We test the converse rather than assuming it. For
the background, require enough labels to distinguish comparisons within
each occurrence and take the least possible number. The choice of this
reading is an additional hypothesis. The two background sizes are derived.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.OpposedExchange
open Realization BinaryLegs BackgroundChoice Finset

variable {i k : ℕ} {U : Type}

abbrev First (x : Central i k) :=
  {a : Fin (i+k) // a ∉ x.1.val} × {b : Fin (i+k) // b ∈ x.2.val}

abbrev Second (y : Opposed i k) :=
  {a : Fin (i+k) // a ∈ y.1.val} × {b : Fin (i+k) // b ∉ y.2.val}

theorem inside {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card {a : Fin n // a ∈ s} = s.card := by
  exact Fintype.card_of_subtype s (fun _ => Iff.rfl)

theorem outside {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card {a : Fin n // a ∉ s} = n - s.card := by
  rw [Fintype.card_subtype_compl (fun a => a ∈ s), inside, Fintype.card_fin]

theorem forward_count (x : Central i k) : Fintype.card (First x) = i * k := by
  rw [Fintype.card_prod, outside, inside, x.1.property, x.2.property, Nat.add_sub_cancel]

theorem backward_count (hk : 0 < k) (y : Opposed i k) :
    Fintype.card (Second y) = (i+1) * (k+1) := by
  rw [Fintype.card_prod, inside, outside, y.1.property, y.2.property,
    show i+k-(k-1) = i+1 by omega, Nat.mul_comm]

def send (x : Central i k) (m : First x) : Opposed i k :=
  (⟨insert m.1.val x.1.val, by rw [card_insert_of_not_mem m.1.property, x.1.property]⟩,
   ⟨x.2.val.erase m.2.val, by rw [card_erase_of_mem m.2.property, x.2.property]⟩)

def undo (hk : 0 < k) (y : Opposed i k) (n : Second y) : Central i k :=
  (⟨y.1.val.erase n.1.val, by rw [card_erase_of_mem n.1.property, y.1.property]; omega⟩,
   ⟨insert n.2.val y.2.val, by rw [card_insert_of_not_mem n.2.property, y.2.property]; omega⟩)

def reversed (x : Central i k) (m : First x) : Second (send x m) :=
  (⟨m.1.val, mem_insert_self _ _⟩, ⟨m.2.val, not_mem_erase _ _⟩)

def restored (hk : 0 < k) (y : Opposed i k) (n : Second y) : First (undo hk y n) :=
  (⟨n.1.val, not_mem_erase _ _⟩, ⟨n.2.val, mem_insert_self _ _⟩)

theorem undo_send (hk : 0 < k) (x : Central i k) (m : First x) :
    undo hk (send x m) (reversed x m) = x := by
  exact Prod.ext (Subtype.ext (erase_insert m.1.property)) (Subtype.ext (insert_erase m.2.property))

theorem send_undo (hk : 0 < k) (y : Opposed i k) (n : Second y) :
    send (undo hk y n) (restored hk y n) = y := by
  exact Prod.ext (Subtype.ext (insert_erase n.1.property)) (Subtype.ext (erase_insert n.2.property))

variable {P : U × Central i k → Prop} {Q : U × Opposed i k → Prop}

abbrev Out (P : U × Central i k → Prop) := Σ x : Subtype P, First x.val.2
abbrev Inward (Q : U × Opposed i k → Prop) := Σ y : Subtype Q, Second y.val.2

/-- The mark is specified before any observed occurrence ratio is used. -/
def Forward (P : U × Central i k → Prop) (Q : U × Opposed i k → Prop) : Prop :=
  ∀ x : Subtype P, ∀ m : First x.val.2, Q (x.val.1, send x.val.2 m)

def Backward (hk : 0 < k) (P : U × Central i k → Prop) (Q : U × Opposed i k → Prop) : Prop :=
  ∀ y : Subtype Q, ∀ n : Second y.val.2, P (y.val.1, undo hk y.val.2 n)

def transfer (f : Forward P Q) (z : Out P) : Inward Q :=
  ⟨⟨(z.1.val.1, send z.1.val.2 z.2), f z.1 z.2⟩, reversed z.1.val.2 z.2⟩

def predecessor (hk : 0 < k) (w : Inward Q) : U × Central i k :=
  (w.1.val.1, undo hk w.1.val.2 w.2)

theorem recovers (hk : 0 < k) (f : Forward P Q) (z : Out P) :
    predecessor hk (transfer f z) = z.1.val := Prod.ext rfl (undo_send hk _ _)

theorem distinct (hk : 0 < k) (f : Forward P Q) : Function.Injective (transfer f) := by
  rintro ⟨x,m⟩ ⟨x',m'⟩ eq
  have p : x = x' := Subtype.ext ((recovers hk f ⟨x,m⟩).symm.trans
    ((congrArg (predecessor hk) eq).trans (recovers hk f ⟨x',m'⟩)))
  subst x'
  exact congrArg (Sigma.mk x) (Prod.ext
    (Subtype.ext (congrArg (fun w : Inward Q => w.2.1.val) eq))
    (Subtype.ext (congrArg (fun w : Inward Q => w.2.2.val) eq)))

theorem inward_ext {x y : Inward Q} (h : x.1.val = y.1.val)
    (a : x.2.1.val = y.2.1.val) (b : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨u,m⟩
  rcases y with ⟨v,n⟩
  have p : u = v := Subtype.ext h
  subst v
  exact congrArg (Sigma.mk u) (Prod.ext (Subtype.ext a) (Subtype.ext b))

theorem covers_iff (hk : 0 < k) (f : Forward P Q) :
    Function.Surjective (transfer f) ↔ Backward hk P Q := by
  constructor
  · intro all y n
    obtain ⟨z, hz⟩ := all ⟨y,n⟩
    change P (predecessor hk (Q := Q) ⟨y,n⟩)
    rw [← hz, recovers]
    exact z.1.property
  · rintro back ⟨y,n⟩
    refine ⟨⟨⟨(y.val.1, undo hk y.val.2 n), back y n⟩, restored hk y.val.2 n⟩, ?_⟩
    exact inward_ext (Prod.ext rfl (send_undo hk y.val.2 n)) rfl rfl

variable [Fintype U]

theorem total_out (P : U × Central i k → Prop) :
    Fintype.card (Out P) = Fintype.card (Subtype P) * (i*k) := by
  rw [Fintype.card_sigma]
  simp only [forward_count]
  simp

theorem total_in (hk : 0 < k) (Q : U × Opposed i k → Prop) :
    Fintype.card (Inward Q) = Fintype.card (Subtype Q) * ((i+1)*(k+1)) := by
  rw [Fintype.card_sigma]
  simp [backward_count hk]

def efficiency (P : U × Central i k → Prop) (Q : U × Opposed i k → Prop) : ℝ :=
  (Fintype.card (Subtype Q) : ℝ) / Fintype.card (Subtype P)

theorem p3_iff [Nonempty (Subtype P)] (hk : 0 < k) (f : Forward P Q) :
    FiniteEfficiency (efficiency P Q) i k ↔ Backward hk P Q := by
  have hp : 0 < (Fintype.card (Subtype P) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := distinct hk f
  have inj : Function.Surjective (transfer f) ↔ Function.Bijective (transfer f) := (and_iff_right h).symm
  rw [FiniteEfficiency, efficiency, factor_product, div_eq_div_iff hp.ne' (by positivity),
    ← covers_iff hk f, inj]

  rw [Fintype.bijective_iff_injective_and_card, and_iff_right h, total_out, total_in hk,
    eq_comm (a := Fintype.card (Subtype P) * _), Nat.mul_comm (Fintype.card (Subtype P))]
  norm_cast

def high (z : Out P) : Subtype P := z.1

def low (f : Forward P Q) (z : Out P) : Subtype Q := (transfer f z).1

theorem sigma_count {A : Type} (B : A → Type) [Fintype A] [∀ a, Fintype (B a)] (x : A) :
    fiberCount (fun w : Sigma B => w.1) x = Fintype.card (B x) := by
  let j : B x → {w : Sigma B // w.1 = x} := fun b => ⟨⟨x,b⟩, rfl⟩
  refine (Fintype.card_congr (Equiv.ofBijective j ⟨?_,?_⟩)).symm
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨y,b⟩, h⟩
    change y = x at h
    subst y
    exact ⟨b,rfl⟩

theorem high_count (x : Subtype P) : fiberCount high x = i * k :=
  (sigma_count (fun c : Subtype P => First c.val.2) x).trans (forward_count x.val.2)

theorem fiber_bij {X Y Z : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (g : Y → Z) (z : Z) : fiberCount (g ∘ e) z = fiberCount g z := by
  let eqv : {x : X // (g ∘ e) x = z} ≃ {y : Y // g y = z} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  exact Fintype.card_congr eqv

theorem low_count (hk : 0 < k) (f : Forward P Q) (b : Backward hk P Q) (y : Subtype Q) :
    fiberCount (low f) y = (i+1)*(k+1) := by
  let e := Equiv.ofBijective (transfer f) ⟨distinct hk f, (covers_iff hk f).mpr b⟩
  refine Eq.trans ?_ ((sigma_count (fun c : Subtype Q => Second c.val.2) y).trans
    (backward_count hk y.val.2))
  exact fiber_bij e (fun z : Inward Q => z.1) y

theorem minimum_flat {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {π : X → Y} {n : ℕ} (flat : ∀ y, fiberCount π y = n) : Minimum π n := by
  refine ⟨(fits_iff π n).mpr (fun y => (flat y).le), ?_⟩
  intro d fit
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (flat y).symm.trans_le ((fits_iff π d).mp fit y)

theorem minimum_before (P : U × Central i k → Prop) [Nonempty (Subtype P)] :
    Minimum (high (P := P)) (i*k) := minimum_flat high_count

variable [Nonempty (Subtype Q)]

theorem minimum_after (hk : 0 < k) (f : Forward P Q) (b : Backward hk P Q) :
    Minimum (low f) ((i+1)*(k+1)) := minimum_flat (low_count hk f b)

variable [Nonempty (Subtype P)]

/-- Once the high fibers are uniform, the minimum-background version of
P5 is exactly constancy of the number of incoming records at low events.
The common number can still fall short of the full reverse degree. -/
theorem p5_iff (hi : 0 < i) (hk : 0 < k) (f : Forward P Q)
    {a b : ℕ} (before : Minimum (high (P := P)) b) (after : Minimum (low f) a) :
    SecondLaw (Real.log ((a : ℝ) / b)) (efficiency P Q) ↔
      ∀ y, fiberCount (low f) y = a := by
  have eb : i*k = b := ((minimum_iff _ _).mp (minimum_before P)).trans
    ((minimum_iff _ _).mp before).symm
  have out : 0 < Fintype.card (Out P) := by
    rw [total_out]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hi hk)
  letI : Nonempty (Out P) := Fintype.card_pos_iff.mp out
  have pa : 0 < a := by rw [(minimum_iff _ _).mp after]; exact capacity_pos _
  have pb : 0 < b := eb ▸ Nat.mul_pos hi hk
  constructor
  · intro eq
    rw [efficiency, background_cross_product (by positivity) (by positivity)
        (by positivity) (by positivity)] at eq
    have nat : a * Fintype.card (Subtype Q) = Fintype.card (Subtype P) * b := by
      exact_mod_cast eq
    have le (y : Subtype Q) : fiberCount (low f) y ≤ a := (fits_iff _ _).mp after.1 y
    have sum : ∑ y, fiberCount (low f) y = ∑ _y : Subtype Q, a := by
      rw [← partition_count, total_out, eb, ← nat, Nat.mul_comm]
      simp
    exact fun y => (sum_eq_sum_iff_of_le (fun j _ => le j)).mp sum y (mem_univ y)
  · intro flat
    exact law_of_regular high (low f) before after high_count flat

/-- Neither a directional occurrence ratio nor an increment is required
as an input. The sufficient test concerns which marked comparisons the
enclosure admits. The converse is specific to the forward-closed model. -/
theorem joint_iff (hi : 0 < i) (hk : 0 < k) (f : Forward P Q)
    {a b : ℕ} (before : Minimum (high (P := P)) b) (after : Minimum (low f) a) :
    (FiniteEfficiency (efficiency P Q) i k ∧
      SecondLaw (Real.log ((a : ℝ) / b)) (efficiency P Q) ∧
      0 < Real.log ((a : ℝ) / b)) ↔ Backward hk P Q := by
  constructor
  · exact fun h => (p3_iff hk f).mp h.1
  · intro back
    have p3 := (p3_iff hk f).mpr back
    have p5 := (p5_iff hi hk f before after).mpr (fun y =>
      (low_count hk f back y).trans (((minimum_iff _ _).mp (minimum_after hk f back)).trans
        ((minimum_iff _ _).mp after).symm))
    exact ⟨p3, p5, (finite_background hi hk p3 p5).1⟩

omit [Nonempty (Subtype Q)] in
/-- Missing even one reverse mark forces a strict surplus in the observed
ratio when all forward marks are included. -/
theorem incomplete (hk : 0 < k) (f : Forward P Q) (gap : ¬ Backward hk P Q) :
    factor i k * factor k i < efficiency P Q := by
  have h := Fintype.card_lt_of_injective_not_surjective (transfer f) (distinct hk f)
    (mt (covers_iff hk f).mp gap)
  rw [total_out, total_in hk, Nat.mul_comm (Fintype.card (Subtype P))] at h
  rw [factor_product, efficiency, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

def centralAll (U : Type) (i k : ℕ) (_ : U × Central i k) : Prop := True
def opposedAll (U : Type) (i k : ℕ) (_ : U × Opposed i k) : Prop := True

/-- Every positive binary comparison admits a model, with any common
nonempty finite set of tags. No observed ratio sets the minimum numbers
of labels in the background. -/
theorem unrestricted (U : Type) [Fintype U] [Nonempty U] (hi : 0 < i) (hk : 0 < k) :
    ∃ f : Forward (centralAll U i k) (opposedAll U i k),
      Minimum (high (P := centralAll U i k)) (i*k) ∧
      Minimum (low f) ((i+1)*(k+1)) ∧
      FiniteEfficiency (efficiency (centralAll U i k) (opposedAll U i k)) i k ∧
      SecondLaw (Real.log ((((i : ℝ)+1)*(k+1)) / (i*k)))
        (efficiency (centralAll U i k) (opposedAll U i k)) ∧
      0 < Real.log ((((i : ℝ)+1)*(k+1)) / (i*k)) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (central_pos i k)
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (opposed_pos hi hk)
  obtain ⟨t⟩ := ‹Nonempty U›
  letI : Nonempty (Subtype (centralAll U i k)) := ⟨⟨(t,x), trivial⟩⟩
  letI : Nonempty (Subtype (opposedAll U i k)) := ⟨⟨(t,y), trivial⟩⟩
  have f : Forward (centralAll U i k) (opposedAll U i k) := fun _ _ => trivial
  have r : Backward hk (centralAll U i k) (opposedAll U i k) := fun _ _ => trivial
  have a := minimum_after hk f r
  have b := minimum_before (centralAll U i k)
  refine ⟨f,b,a,?_⟩
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using (joint_iff hi hk f b a).mpr r

/-- At i = k = 1, require place zero in the first peer to be a tail at
the central comparison. This discards two of four central pairs. -/
def half (x : Unit × Central 1 1) : Prop := (0 : Fin 2) ∈ x.2.1.val

theorem half_counts :
    Fintype.card (Subtype half) = 2 ∧ Fintype.card (Subtype (opposedAll Unit 1 1)) = 1 := by
  constructor
  · let s := univ.filter (fun x : Unit × Central 1 1 => (0 : Fin 2) ∈ x.2.1.val)
    rw [Fintype.card_of_subtype s (fun x => by simp [s, half])]
    decide +kernel
  · rw [Fintype.card_of_subtype univ (fun x => by simp [opposedAll]), card_univ]
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul, Opposed, cell_count,
      Coins.W_eq_choose]
    decide

/-- Every low occurrence is covered and has the same incoming count.
Two of the four reverse marks are missing. The increment is ln 2 and
P5 holds, whereas the P3 prediction 1/4 misses the actual 1/2. -/
theorem partial_coverage :
    ∃ f : Forward half (opposedAll Unit 1 1),
      Minimum (high (P := half)) 1 ∧ Minimum (low f) 2 ∧
      (∀ y, fiberCount (low f) y = 2) ∧
      efficiency half (opposedAll Unit 1 1) = 1/2 ∧
      SecondLaw (Real.log 2) (efficiency half (opposedAll Unit 1 1)) ∧
      ¬ FiniteEfficiency (efficiency half (opposedAll Unit 1 1)) 1 1 ∧
      ¬ Backward (by decide) half (opposedAll Unit 1 1) := by
  obtain ⟨hp,hq⟩ := half_counts
  letI : Nonempty (Subtype half) := Fintype.card_pos_iff.mp (by rw [hp]; decide)
  letI : Nonempty (Subtype (opposedAll Unit 1 1)) := Fintype.card_pos_iff.mp (by rw [hq]; decide)
  have f : Forward half (opposedAll Unit 1 1) := fun _ _ => trivial
  have flat (y : Subtype (opposedAll Unit 1 1)) : fiberCount (low f) y = 2 := by
    obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp hq
    have u : univ = ({y} : Finset (Subtype (opposedAll Unit 1 1))) := by
      ext w
      simp [(hz w).trans (hz y).symm]
    have h := (partition_count (low f)).symm
    rw [u, sum_singleton, total_out, hp] at h
    exact h
  have before : Minimum (high (P := half)) 1 := minimum_before half
  have after := minimum_flat flat
  have actual : efficiency half (opposedAll Unit 1 1) = 1/2 := by
    norm_num [efficiency, hp, hq]
  have p3 : ¬ FiniteEfficiency (efficiency half (opposedAll Unit 1 1)) 1 1 := by
    norm_num [actual, FiniteEfficiency, factor]
  refine ⟨f,before,after,flat,actual,?_,p3,mt (p3_iff (by decide) f).mpr p3⟩
  simpa using (p5_iff (by decide) (by decide) f before after).mpr flat

end R2D.PartI.OpposedExchange
