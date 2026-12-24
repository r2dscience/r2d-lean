import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Addendum 201.3–4. What survives a return?

A position is a gap between two marks. The mark at its outgoing cut
labels the edge from that position to its successor. A comparison
is a list of cut labels with directions. No orientation is privileged.
-/

namespace R2D201.Transport

open Finset

variable {α β : Type*}

/-- A permutation with a single orbit. -/
def Connected (s : Equiv.Perm α) : Prop :=
  ∀ u v, ∃ n : ℕ, s^[n] u = v

/-- Each recorded crossing must start where the preceding one ends. -/
inductive Trace (s : Equiv.Perm α) : α → α → List (α × Bool) → Prop where
  | stay (a : α) : Trace s a a []
  | forward {a z l} : Trace s (s a) z l → Trace s a z ((a,true) :: l)
  | backward {a z l} : Trace s a z l → Trace s (s a) z ((a,false) :: l)

variable [DecidableEq α]

def tally (l : List (α × Bool)) (i : α) (d : Bool) : ℕ := l.count (i,d)

def current (l : List (α × Bool)) (i : α) : ℤ :=
  (tally l i true : ℤ) - tally l i false

def paired (l : List (α × Bool)) (i : α) : ℕ :=
  min (tally l i true) (tally l i false)

def visits (s : Equiv.Perm α) (l : List (α × Bool)) (i : α) : ℕ :=
  tally l i true + tally l (s.symm i) false

def occupied (a i : α) : ℤ := if a = i then 1 else 0

/-- Propagate a single chosen color through actual recorded flips at its cut. -/
def finalColor (i : α) : List (α × Bool) → Bool → Bool
  | [], x => x
  | (a,_) :: l, x => finalColor i l (if a = i then !x else x)

def Reversal (l : List (α × Bool)) : Prop :=
  ∀ (i : α) (x : Bool), finalColor i l x = !x

variable {s : Equiv.Perm α} {a z : α} {l : List (α × Bool)}

theorem current_cons (a i : α) (d : Bool) (l : List (α × Bool)) :
    current ((a,d)::l) i =
      current l i + (if d then occupied a i else -occupied a i) := by
  cases d <;> by_cases h : a = i <;>
    simp [current, tally, List.count_cons, occupied, h] <;> omega

/-- Exact local balance, proved by concatenating individual comparisons. -/
theorem balance (h : Trace s a z l) (i : α) :
    occupied z i - occupied a i = current l (s.symm i) - current l i := by
  induction h with
  | stay => simp [current, tally]
  | @forward u _ _ _ ih =>
    have hx : occupied u (s.symm i) = occupied (s u) i := by
      simp only [occupied, Equiv.eq_symm_apply]
    rw [current_cons, current_cons, hx]
    simp only [if_true]
    omega
  | @backward u _ _ _ ih =>
    have hx : occupied u (s.symm i) = occupied (s u) i := by
      simp only [occupied, Equiv.eq_symm_apply]
    rw [current_cons, current_cons, hx]
    simp only [Bool.false_eq_true, if_false]
    omega

omit [DecidableEq α] in
theorem constant_of_successor {γ : Type*} (hs : Connected s)
    (g : α → γ) (hg : ∀ i, g (s i) = g i) (u v : α) : g u = g v := by
  obtain ⟨n, rfl⟩ := hs u v
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hg, ih]

/-- A closed record has exactly one signed current value on a connected ring. -/
theorem constant_current (hs : Connected s) (h : Trace s a a l) (u v : α) :
    current l u = current l v := by
  apply constant_of_successor hs (current l) _ u v
  intro i
  have b := balance h (s i)
  rw [Equiv.symm_apply_apply] at b
  omega

/-- The complete endpoint difference leaves at most one free signed count. -/
theorem current_offset {l' : List (α × Bool)} (hs : Connected s)
    (h : Trace s a z l) (h' : Trace s a z l') (u v : α) :
    current l u - current l' u = current l v - current l' v := by
  apply constant_of_successor hs (fun i => current l i - current l' i) _ u v
  intro i
  have b := balance h (s i)
  have b' := balance h' (s i)
  rw [Equiv.symm_apply_apply] at b b'
  dsimp only
  omega

theorem color_parity (l : List (α × Bool)) (i : α) (x : Bool) :
    finalColor i l x = !x ↔ current l i % 2 = 1 := by
  induction l generalizing x with
  | nil => cases x <;> simp [finalColor, current, tally]
  | cons hd l ih =>
    obtain ⟨u,d⟩ := hd
    rw [finalColor, current_cons]
    by_cases he : u = i
    · subst u
      rw [if_pos rfl]
      have h : (finalColor i l (!x) = !x) ↔ ¬(finalColor i l (!x) = !(!x)) := by
        cases x <;> cases hv : finalColor i l (!_) <;> simp_all
      rw [h, ih]
      cases d <;> simp [occupied] <;> omega
    · simp [he, occupied, ih]

theorem reversal_iff (hs : Connected s) (h : Trace s a a l) (i : α) :
    Reversal l ↔ current l i % 2 = 1 := by
  constructor
  · exact fun rev => (color_parity l i true).mp (rev i true)
  · intro odd j x
    rw [color_parity, constant_current hs h j i]
    exact odd

/-- 201.3. Complete subordinate reversal forces nonzero circulation. -/
theorem complete_reversal_forces_circulation (hs : Connected s)
    (h : Trace s a a l) (rev : Reversal l) :
    ∃ J : ℤ, J % 2 = 1 ∧ J ≠ 0 ∧ ∀ i, current l i = J := by
  have odd := (reversal_iff hs h a).mp rev
  exact ⟨current l a, odd, by omega, fun i => constant_current hs h i a⟩


/-- Occurrences counted at departure. -/
theorem visits_formula (hs : Connected s) (h : Trace s a a l) (i : α) :
    visits s l i = (current l a).natAbs + paired l (s.symm i) + paired l i := by
  have h₁ := constant_current hs h i a
  have h₂ := constant_current hs h (s.symm i) a
  unfold visits current paired at *
  omega

theorem cut_total (l : List (α × Bool)) (i : α) :
    tally l i true + tally l i false = (current l i).natAbs + 2 * paired l i := by
  unfold current paired
  omega

theorem every_place_visited (hs : Connected s) (h : Trace s a a l) (rev : Reversal l)
    (i : α) : 1 ≤ visits s l i := by
  have ho := (reversal_iff hs h a).mp rev
  rw [visits_formula hs h]
  omega

variable [Fintype α]

theorem record_length (l : List (α × Bool)) :
    l.length = ∑ i, (tally l i true + tally l i false) := by
  induction l with
  | nil => simp [tally]
  | cons hd l ih =>
    obtain ⟨u,d⟩ := hd
    simp only [List.length_cons, ih, tally]
    cases d <;> simp [List.count_cons, Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm]

/-- Corollary 201.3.1. Separate net circuits from compensating pairs. -/
theorem length_formula (hs : Connected s) (h : Trace s a a l) :
    l.length = Fintype.card α * (current l a).natAbs + 2 * ∑ i, paired l i := by
  rw [record_length]
  calc
    _ = ∑ i, ((current l a).natAbs + 2 * paired l i) := by
      exact sum_congr rfl fun i _ => by rw [cut_total, constant_current hs h i a]
    _ = _ := by simp [sum_add_distrib, mul_sum]

theorem length_lower (hs : Connected s) (h : Trace s a a l) (rev : Reversal l) :
    Fintype.card α ≤ l.length := by
  have ho := (reversal_iff hs h a).mp rev
  have ha : 1 ≤ (current l a).natAbs := by omega
  have hh := Nat.mul_le_mul_left (Fintype.card α) ha
  rw [length_formula hs h]
  omega

theorem shortest_no_pairs (hs : Connected s) (h : Trace s a a l) (rev : Reversal l)
    (hL : l.length = Fintype.card α) :
    (current l a).natAbs = 1 ∧ ∀ i, paired l i = 0 := by
  have ho := (reversal_iff hs h a).mp rev
  have len := length_formula hs h
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hu : Fintype.card α * (current l a).natAbs ≤ Fintype.card α * 1 := by omega
  have hv := Nat.le_of_mul_le_mul_left hu hn
  have hw : (current l a).natAbs = 1 := by omega
  refine ⟨hw, ?_⟩
  rw [hw, mul_one] at len
  have hz : ∑ i, paired l i = 0 := by omega
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ _)

/-- Every position occurs once, in the same orientation throughout. -/
theorem shortest_reversal (hs : Connected s) (h : Trace s a a l) (rev : Reversal l)
    (hL : l.length = Fintype.card α) :
    (∀ i, visits s l i = 1) ∧
    ((∀ i, tally l i true = 1 ∧ tally l i false = 0) ∨
     (∀ i, tally l i true = 0 ∧ tally l i false = 1)) := by
  obtain ⟨hw, hz⟩ := shortest_no_pairs hs h rev hL
  constructor
  · intro i
    rw [visits_formula hs h i, hw, hz, hz]
  · by_cases hj : current l a = 1
    · left
      intro i
      have hc := constant_current hs h i a
      have hp := hz i
      unfold current paired at *
      omega
    · right
      intro i
      have hc := constant_current hs h i a
      have hp := hz i
      unfold current paired at *
      omega

section Coarsen

/-- The fine positions in each projected position form an arc. Its last cut
is retained. The next fine position lies in the next projected arc.
All nonretained cuts lie within single arcs. -/
structure Contraction {A B : Type*} (u : Equiv.Perm A) (v : Equiv.Perm B) where
  point : A → B
  cut : B → A
  left (j : B) : point (cut j) = j
  right (j : B) : point (u (cut j)) = v j
  inside (i : A) : cut (point i) ≠ i → point (u i) = point i

variable {t : Equiv.Perm β} (p : Contraction s t)

namespace Contraction

omit [Fintype α] [DecidableEq α] in
theorem point_onto : Function.Surjective p.point := fun j => ⟨p.cut j, p.left j⟩

omit [Fintype α] [DecidableEq α] in
theorem cut_injective : Function.Injective p.cut := Function.LeftInverse.injective p.left

/-- Delete all internal crossings, preserving the orientation of each retained cut. -/
def project : List (α × Bool) → List (β × Bool)
  | [] => []
  | (i,d) :: r => if p.cut (p.point i) = i then (p.point i,d) :: project r
                   else project r

omit [Fintype α] in
theorem trace_project (h : Trace s a z l) :
    Trace t (p.point a) (p.point z) (p.project l) := by
  induction h with
  | stay => exact .stay _
  | @forward u _ _ _ ih =>
    rw [project]
    split
    next he =>
      have hx : p.point (s u) = t (p.point u) := by
        rw [← p.right (p.point u), he]
      rw [hx] at ih
      exact .forward ih
    next he =>
      rw [p.inside u he] at ih
      exact ih
  | @backward u _ _ _ ih =>
    rw [project]
    split
    next he =>
      have hx : p.point (s u) = t (p.point u) := by
        rw [← p.right (p.point u), he]
      rw [hx]
      exact .backward ih
    next he =>
      rw [p.inside u he]
      exact ih

variable [DecidableEq β]

omit [Fintype α] in
theorem tally_project (l : List (α × Bool)) (j : β) (d : Bool) :
    tally (p.project l) j d = tally l (p.cut j) d := by
  induction l with
  | nil => rfl
  | cons hd l ih =>
    obtain ⟨u,v⟩ := hd
    unfold tally at *
    by_cases h : u = p.cut j
    · subst u
      simp [project, p.left, List.count_cons, ih]
    · by_cases he : p.cut (p.point u) = u
      · have hj : p.point u ≠ j := fun hx => h (by rw [← hx, he])
        simp [project, he, List.count_cons, h, hj, ih]
      · simp [project, he, List.count_cons, h, ih]

omit [Fintype α] in
theorem current_project (l : List (α × Bool)) (j : β) :
    current (p.project l) j = current l (p.cut j) := by
  simp [current, p.tally_project]

omit [Fintype α] in
theorem reversal_project (rev : Reversal l) : Reversal (p.project l) := by
  intro j x
  rw [color_parity, p.current_project]
  exact (color_parity _ _ _).mp (rev (p.cut j) x)

/-- Sum of inherited fine counts along one projected arc. -/
def inherited (w : α → ℕ) (j : β) : ℕ :=
  ∑ i, if p.point i = j then w i else 0

def width (j : β) := (Finset.univ.filter (fun i => p.point i = j)).card

omit [DecidableEq α] in
theorem inherited_unit (j : β) :
    p.inherited (fun _ => 1) j = p.width j := by
  simp [inherited, width, ← sum_filter]

omit [DecidableEq α] in
theorem width_pos (j : β) : 0 < p.width j := by
  exact card_pos.mpr ⟨p.cut j, mem_filter.mpr ⟨mem_univ _, p.left j⟩⟩

omit [DecidableEq α] in
theorem inherited_total [Fintype β] (w : α → ℕ) :
    ∑ j, p.inherited w j = ∑ i, w i := by
  unfold inherited
  rw [sum_comm]
  simp

omit [DecidableEq α] in
theorem total_width [Fintype β] : ∑ j, p.width j = Fintype.card α := by
  simp only [← p.inherited_unit]
  rw [p.inherited_total]
  simp

/-- Theorem 201.4. In a shortest reversal, inherited fine occurrences
count every gap on the arc. A visible departure counts the whole arc once. -/
theorem two_departure_counts (hs : Connected s) (h : Trace s a a l) (rev : Reversal l)
    (hL : l.length = Fintype.card α) (j : β) :
    p.inherited (visits s l) j = p.width j ∧ visits t (p.project l) j = 1 := by
  obtain ⟨hv, hdir⟩ := shortest_reversal hs h rev hL
  constructor
  · rw [funext hv, p.inherited_unit]
  · rw [visits, p.tally_project, p.tally_project]
    rcases hdir with hdir | hdir
    · rw [(hdir _).1, (hdir _).2]
    · rw [(hdir _).1, (hdir _).2]


/-- Count distinct native possibilities, including those with the same fine location. -/
theorem inherited_multiplicity {Q : Type*} [Fintype Q]
    (loc : Q → α) (j : β) :
    p.inherited (fun i => ∑ q : Q, if loc q = i then 1 else 0) j =
      ∑ q : Q, if p.point (loc q) = j then 1 else 0 := by
  unfold inherited
  calc
    _ = ∑ i, ∑ q : Q, if loc q = i then (if p.point i = j then 1 else 0) else 0 := by
      refine sum_congr rfl ?_
      intro i _
      by_cases h : p.point i = j <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      simp

/-- Multiply a signed answer over all the gaps on an arc. -/
def arcProduct (x : α → ℤ) (j : β) : ℤ :=
  ∏ i, if p.point i = j then x i else 1

omit [DecidableEq α] in
theorem target_product [Fintype β] (b : α → ℤ) :
    ∏ j, p.arcProduct b j = ∏ i, b i := by
  unfold arcProduct
  rw [prod_comm]
  simp

/-- On an arc, the two occurrences of each interior mark cancel. -/
theorem endpoint_product (x : α → ℤ) (hx : ∀ i, x i * x i = 1) (j : β) :
    p.arcProduct (fun i => x (s.symm i) * x i) j =
      x (p.cut (t.symm j)) * x (p.cut j) := by
  let g := fun i => if p.point i = j then x (s.symm i) else 1
  let f := fun i => if p.point i = j then x i else 1
  calc
    _ = (∏ i, g i) * (∏ i, f i) := by
      rw [← prod_mul_distrib]
      unfold arcProduct
      refine prod_congr rfl ?_
      intro i _
      by_cases h : p.point i = j <;> simp [g, f, h]
    _ = (∏ i, g (s i) * f i) := by rw [prod_mul_distrib, Equiv.prod_comp s g]
    _ = ∏ i, ((if i = p.cut (t.symm j) then x i else 1) *
          (if i = p.cut j then x i else 1)) := by
      refine prod_congr rfl ?_
      intro i _
      simp only [g, f, Equiv.symm_apply_apply]
      by_cases h : ∃ k, i = p.cut k
      · obtain ⟨k,rfl⟩ := h
        simp only [p.right, p.left, p.cut_injective.eq_iff, Equiv.eq_symm_apply]
      · have hne (k : β) : i ≠ p.cut k := fun e => h ⟨k,e⟩
        rw [p.inside i (Ne.symm (hne _)), if_neg (hne _), if_neg (hne _)]
        split <;> simp [hx]
    _ = _ := by rw [prod_mul_distrib]; simp

theorem exceptional_factor (u : α) (j : β) :
    p.arcProduct (fun i => if i = u then -1 else 1) j =
    if p.point u = j then -1 else 1 := by
  unfold arcProduct
  calc
    _ = ∏ i, if i = u then (if p.point i = j then (-1 : ℤ) else 1) else 1 := by
      refine prod_congr rfl ?_
      intro i _
      by_cases h : i = u <;> simp [h]
    _ = _ := by simp

/-- The endpoints of the coarse gap read a single exception on the
unique arc containing the fine exception. -/
theorem single_exception (x b : α → ℤ) (u : α) (hx : ∀ i, x i * x i = 1)
    (h : ∀ i, x (s.symm i) * x i = b i * (if i = u then -1 else 1)) (j : β) :
    x (p.cut (t.symm j)) * x (p.cut j) =
      p.arcProduct b j * (if p.point u = j then -1 else 1) := by
  rw [← p.endpoint_product x hx, ← p.exceptional_factor u]
  unfold arcProduct
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  by_cases he : p.point i = j <;> simp [he,h]


include p in
omit [DecidableEq α] [DecidableEq β] [Fintype α] in
/-- Every fine route between retained marks yields a route on the projected ring. -/
theorem projected_connected (hs : Connected s) : Connected t := by
  have reach (i : α) (k : ℕ) : ∃ r : ℕ, t^[r] (p.point i) = p.point (s^[k] i) := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨r,hr⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases h : p.cut (p.point (s^[k] i)) = s^[k] i
      · refine ⟨r+1, ?_⟩
        rw [Function.iterate_succ_apply', hr, ← p.right, h]
      · exact ⟨r, hr.trans (p.inside _ h).symm⟩
  intro u v
  obtain ⟨k,hk⟩ := hs (p.cut u) (p.cut v)
  obtain ⟨r,hr⟩ := reach (p.cut u) k
  rw [hk, p.left, p.left] at hr
  exact ⟨r,hr⟩

/-- The projected shortest reversal uses precisely the number of retained cuts. -/
theorem shortest_project [Fintype β] (hs : Connected s)
    (h : Trace s a a l) (rev : Reversal l) (hL : l.length = Fintype.card α) :
    Trace t (p.point a) (p.point a) (p.project l) ∧ Reversal (p.project l) ∧
      (p.project l).length = Fintype.card β := by
  refine ⟨p.trace_project h, p.reversal_project rev, ?_⟩
  rw [record_length]
  rcases (shortest_reversal hs h rev hL).2 with hd|hd
  · simp [p.tally_project, fun i => (hd i).1, fun i => (hd i).2]
  · simp [p.tally_project, fun i => (hd i).1, fun i => (hd i).2]

variable {γ : Type*} {u : Equiv.Perm γ}

/-- Replace first by arcs and then by larger arcs. -/
def thenArc (q : Contraction t u) : Contraction s u where
  point i := q.point (p.point i)
  cut j := p.cut (q.cut j)
  left j := by simp [p.left, q.left]
  right j := by simp [p.right, q.right]
  inside i h := by
    by_cases he : p.cut (p.point i) = i
    · have hn : q.cut (q.point (p.point i)) ≠ p.point i := by
        intro hx
        exact h (by rw [hx, he])
      have hh := p.right (p.point i)
      rw [he] at hh
      rw [hh, q.inside _ hn]
    · rw [p.inside _ he]

omit [Fintype α] in
theorem project_project (q : Contraction t u) (l : List (α × Bool)) :
    q.project (p.project l) = (p.thenArc q).project l := by
  induction l with
  | nil => rfl
  | cons hd l ih =>
    obtain ⟨i,d⟩ := hd
    by_cases h : p.cut (p.point i) = i
    · have hh : p.cut (q.cut (q.point (p.point i))) = i ↔
          q.cut (q.point (p.point i)) = p.point i := by
        constructor
        · intro hx
          exact p.cut_injective (hx.trans h.symm)
        · intro hx
          rw [hx,h]
      simp [project, thenArc, h, hh, ih]
    · have hn : p.cut (q.cut (q.point (p.point i))) ≠ i := by
        intro hx
        exact h (by
          have hy := congrArg p.point hx
          rw [p.left] at hy
          rw [hy] at hx
          exact hx)
      simp [project, thenArc, h, hn, ih]

theorem inherited_inherited [Fintype β] [DecidableEq γ]
    (q : Contraction t u) (w : α → ℕ) (j : γ) :
    q.inherited (p.inherited w) j = (p.thenArc q).inherited w j := by
  unfold inherited
  calc
    _ = ∑ k, ∑ i, if p.point i = k then (if q.point k = j then w i else 0) else 0 := by
      refine sum_congr rfl ?_
      intro k _
      by_cases he : q.point k = j <;> simp [he]
    _ = _ := by
      rw [sum_comm]
      simp [thenArc]

end Contraction
end Coarsen

omit [DecidableEq α] in
theorem returns_at_card (hs : Connected s) (a : α) :
    s^[Fintype.card α] a = a := by
  have hc : s.IsCycleOn (↑(univ : Finset α)) := by
    rw [Finset.coe_univ]
    refine ⟨⟨fun _ _ => trivial, s.injective.injOn, ?_⟩, ?_⟩
    · exact fun y _ => ⟨s.symm y, trivial, s.apply_symm_apply y⟩
    · intro x _ y _
      obtain ⟨k,hk⟩ := hs x y
      exact ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, hk]⟩
  simpa only [card_univ, Equiv.Perm.coe_pow] using hc.pow_card_apply (mem_univ a)

def step (s : Equiv.Perm α) (d : Bool) : Equiv.Perm α := if d then s else s⁻¹

omit [Fintype α] [DecidableEq α] in
theorem straight_trace (s : Equiv.Perm α) (d : Bool) (a : α) (m : ℕ) :
    ∃ l : List (α × Bool), Trace s a ((step s d)^[m] a) l ∧
      l.length = m ∧ ∀ e ∈ l, e.2 = d := by
  induction m generalizing a with
  | zero => exact ⟨[], .stay _, rfl, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨l, h, hl, hd⟩ := ih (step s d a)
    cases d with
    | true =>
      exact ⟨(a,true)::l, .forward h, by simp [hl], by rw [List.forall_mem_cons]; exact ⟨rfl,hd⟩⟩
    | false =>
      refine ⟨(s.symm a,false)::l, ?_, by simp [hl], by rw [List.forall_mem_cons]; exact ⟨rfl,hd⟩⟩
      have hb := Trace.backward (a:=s.symm a) h
      rw [Equiv.apply_symm_apply] at hb
      exact hb

/-- Both orientations attain the lower bound on every finite connected ring. -/
theorem shortest_exists (hs : Connected s) (a : α) (d : Bool) :
    ∃ l : List (α × Bool), Trace s a a l ∧ Reversal l ∧
      l.length = Fintype.card α ∧ ∀ e ∈ l, e.2 = d := by
  have he : (step s d)^[Fintype.card α] a = a := by
    have hp : s ^ Fintype.card α = (1 : Equiv.Perm α) := by
      ext i
      rw [Equiv.Perm.coe_pow, returns_at_card hs]
      rfl
    rw [← Equiv.Perm.coe_pow]
    cases d <;> simp [step, inv_pow, hp]
  obtain ⟨l,h,hl,hd⟩ := straight_trace s d a (Fintype.card α)
  rw [he] at h
  refine ⟨l, h, ?_, hl, hd⟩
  have hz (i : α) : paired l i = 0 := by
    have hmem : (i,!d) ∉ l := by
      intro hm
      have hn := hd (i,!d) hm
      cases d <;> contradiction
    have hzero := List.count_eq_zero_of_not_mem hmem
    cases d <;> simp [paired,tally] at hzero ⊢ <;> omega
  have hlen := length_formula hs h
  simp only [hl,hz,sum_const_zero,mul_zero,add_zero] at hlen
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hu : 1 = (current l a).natAbs :=
    Nat.mul_left_cancel hn (by simpa using hlen)
  rw [reversal_iff hs h a]
  omega

end R2D201.Transport
