import Mathlib.Data.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# What the three pair catalogs retain

The two path labels on each ray give eight complete readings. Pair records
are projections obtained by forgetting one label. The total at each pair is
the same in both parity classes. In units of the reference length squared,
the triangle area is sqrt(3)/4 times the integer score C.
-/

namespace R2D207.Triangles

set_option autoImplicit false

abbrev Triple := Bool × Bool × Bool

def odd (x : Triple) : Bool := xor x.1 (xor x.2.1 x.2.2)

/-- The three separate catalogs in order BC, AC, AB. -/
def pairs {α : Type*} [Add α] (w : Triple → α) (a b : Bool) : α × α × α :=
  (w (false,a,b) + w (true,a,b), w (a,false,b) + w (a,true,b),
   w (a,b,false) + w (a,b,true))

def table {α : Type*} (e o : α) (x : Triple) : α := if odd x then o else e

/-- Every named pair occurs e + o times at each setting. -/
theorem table_pairs {α : Type*} [AddCommMonoid α] (e o : α) (a b : Bool) :
    pairs (table e o) a b = (e+o,e+o,e+o) := by
  cases a <;> cases b <;> simp [pairs, table, odd, add_comm]

/-- Over any cancellative additive count system, fixing all pair totals
determines the joint array up to its two values at 000 and 001. -/
theorem two_entries {α : Type*} [AddCancelCommMonoid α] {w : Triple → α} {m : α}
    (h : ∀ a b, pairs w a b = (m,m,m)) :
    w = table (w (false,false,false)) (w (false,false,true)) := by
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp only [pairs, Prod.mk.injEq] at h00 h01 h10 h11
  have e010 := add_left_cancel (h00.2.1.trans h00.2.2.symm)
  have e100 := add_left_cancel (h00.1.trans h00.2.2.symm)
  have e011 := add_left_cancel (h01.2.1.trans ((add_comm _ _).trans h00.2.2).symm)
  have e101 := add_left_cancel (h01.1.trans ((add_comm _ _).trans h00.2.2).symm)
  have e110 := add_left_cancel (h10.1.trans h01.2.2.symm)
  have e111 := add_left_cancel (h11.1.trans ((add_comm _ _).trans h01.2.1).symm)
  funext x
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [table, odd, e010, e100, e011, e101, e110, e111]

theorem finite_tables_iff (w : Triple → ℕ) (m : ℕ) :
    (∀ a b, pairs w a b = (m,m,m)) ↔
    ∃ e o : ℕ, e+o = m ∧ w = table e o := by
  constructor
  · intro h
    exact ⟨_,_,congrArg (fun p => p.2.2) (h false false),two_entries h⟩
  · rintro ⟨e,o,rfl,rfl⟩
    exact table_pairs e o

abbrev JointTables (m : ℕ) :=
  {w : Triple → ℕ // ∀ a b, pairs w a b = (m,m,m)}

/-- One integer count at 000 indexes every realization of the pair catalogs. -/
def tableEquiv (m : ℕ) : Fin (m+1) ≃ JointTables m where
  toFun i := ⟨table i.val (m-i.val), by
    intro a b
    rw [table_pairs, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]⟩
  invFun w := ⟨w.val (false,false,false), by
    have h : w.val (false,false,false) + w.val (false,false,true) = m :=
      congrArg (fun p => p.2.2) (w.property false false)
    omega⟩
  left_inv i := by
    apply Fin.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    change table (w.val (false,false,false)) (m-w.val (false,false,false)) = w.val
    have h : w.val (false,false,false) + w.val (false,false,true) = m :=
      congrArg (fun p => p.2.2) (w.property false false)
    rw [show m-w.val (false,false,false) = w.val (false,false,true) by omega]
    exact (two_entries w.property).symm

theorem finite_table_count (m : ℕ) : Nat.card (JointTables m) = m+1 := by
  rw [Nat.card_congr (tableEquiv m).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem equal_pair_counts :
    pairs (table (1 : ℕ) 0) = pairs (table 0 1) := by
  funext a b
  rw [table_pairs, table_pairs, add_comm]

/-- AB and BC now retain the requirement that both reports describe the
same triple. A sum over matching complete labels defines the linked count. -/
def linked {α : Type*} [AddCommMonoid α] (w : Triple → α)
    (ab bc : Bool × Bool) : α :=
  ∑ x : Triple, if (x.1,x.2.1) = ab ∧ (x.2.1,x.2.2) = bc then w x else 0

theorem linked_cell {α : Type*} [AddCommMonoid α] (w : Triple → α) (a b c : Bool) :
    linked w (a,b) (b,c) = w (a,b,c) := by
  unfold linked
  rw [Finset.sum_eq_single (a,b,c)]
  · simp
  · rintro ⟨i,j,k⟩ _ h
    split
    · rename_i hmatch
      simp only [ne_eq, Prod.mk.injEq] at hmatch h
      exact (h ⟨hmatch.1.1,hmatch.1.2,hmatch.2.2⟩).elim
    · rfl
  · simp

theorem linked_injective {α : Type*} [AddCommMonoid α] :
    Function.Injective (linked (α := α)) := by
  intro u v h
  funext x
  rcases x with ⟨a,b,c⟩
  rw [← linked_cell u a b c, ← linked_cell v a b c, h]

def radius (a : Bool) : ℕ := if a then 2 else 1

def C (x : Triple) : ℕ :=
  radius x.1 * radius x.2.1 + radius x.2.1 * radius x.2.2 + radius x.2.2 * radius x.1

theorem C_even (x : Triple) : odd x = false ↔ C x = 3 ∨ C x = 8 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem C_odd (x : Triple) : odd x = true ↔ C x = 5 ∨ C x = 12 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem C_separates {x y : Triple} (h : C x = C y) : odd x = odd y := by
  apply Bool.eq_iff_iff.mpr
  rw [C_odd, C_odd, h]

theorem disjoint_values {x y : Triple} (he : odd x = false) (ho : odd y = true) :
    C x ≠ C y := by
  intro h
  have k := C_separates h
  simp [he, ho] at k

noncomputable section

def area (x : Triple) : ℝ := Real.sqrt 3 / 4 * C x

theorem area_separates {x y : Triple} (h : area x = area y) : odd x = odd y := by
  have hp : 0 < Real.sqrt 3 / 4 := by positivity
  have eq := mul_left_cancel₀ hp.ne' h
  exact C_separates (by exact_mod_cast eq)

def uniform (w : Triple → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ a b, pairs w a b = (1/4,1/4,1/4)

def cells (t : ℝ) := table ((1+t)/8) ((1-t)/8)

def contrast (w : Triple → ℝ) := ∑ x, if odd x then -w x else w x

theorem uniform_cells {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) : uniform (cells t) := by
  constructor
  · intro x
    unfold cells table
    split <;> linarith
  · intro a b
    rw [cells, table_pairs, show (1+t)/8 + (1-t)/8 = 1/4 by ring]

theorem uniform_iff (w : Triple → ℝ) :
    uniform w ↔ ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ w = cells t := by
  constructor
  · rintro ⟨hn,h⟩
    have h0 : w (false,false,false) + w (false,false,true) = 1/4 :=
      congrArg (fun p => p.2.2) (h false false)
    refine ⟨8*w (false,false,false)-1,?_,?_,?_⟩
    · linarith [hn (false,false,false)]
    · linarith [hn (false,false,true)]
    · unfold cells
      rw [show (1 + (8*w (false,false,false)-1))/8 = w (false,false,false) by ring]
      rw [show (1 - (8*w (false,false,false)-1))/8 = w (false,false,true) by linarith]
      exact two_entries h
  · rintro ⟨_,hl,hu,rfl⟩
    exact uniform_cells hl hu

theorem cells_total (t : ℝ) : ∑ x, cells t x = 1 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, cells, table, odd]
  ring

theorem contrast_cells (t : ℝ) : contrast (cells t) = t := by
  simp [contrast, Fintype.sum_prod_type, Fintype.sum_bool, cells, table, odd]
  ring

theorem reconstruct {w : Triple → ℝ} (h : uniform w) : w = cells (contrast w) := by
  obtain ⟨t,_,_,rfl⟩ := (uniform_iff w).mp h
  rw [contrast_cells]

theorem contrast_bounds {w : Triple → ℝ} (h : uniform w) :
    -1 ≤ contrast w ∧ contrast w ≤ 1 := by
  obtain ⟨t,hl,hu,rfl⟩ := (uniform_iff w).mp h
  rw [contrast_cells]
  exact ⟨hl,hu⟩

/-- Integer multiplicities e and o normalize to the stated interval parameter. -/
theorem finite_normalization (e o : ℕ) (hp : 0 < e+o) :
    cells (((e:ℝ)-o)/(e+o)) =
      fun x => (table e o x : ℝ)/(4*((e:ℝ)+o)) := by
  have hn : (e:ℝ)+o ≠ 0 := by exact_mod_cast hp.ne'
  funext x
  unfold cells table
  split <;> field_simp <;> ring

def statistic (w g : Triple → ℝ) : ℝ := ∑ x, w x * g x

/-- Every retained scalar mean is affine on this fiber. -/
theorem affine (t : ℝ) (g : Triple → ℝ) :
    statistic (cells t) g =
      ((1+t)*statistic (cells 1) g + (1-t)*statistic (cells (-1)) g)/2 := by
  unfold statistic
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold cells table
  split <;> ring

/-- One additional mean determines the whole table precisely when that
mean distinguishes the two parity endpoints. -/
theorem one_statistic_iff (g : Triple → ℝ) :
    (∀ u v, uniform u → uniform v → statistic u g = statistic v g → u = v) ↔
    statistic (cells 1) g ≠ statistic (cells (-1)) g := by
  constructor
  · intro h he
    have eq := congrArg contrast
      (h _ _ (uniform_cells (by norm_num) le_rfl) (uniform_cells le_rfl (by norm_num)) he)
    rw [contrast_cells, contrast_cells] at eq
    norm_num at eq
  · intro h u v hu hv he
    obtain ⟨s,_,_,rfl⟩ := (uniform_iff u).mp hu
    obtain ⟨t,_,_,rfl⟩ := (uniform_iff v).mp hv
    rw [affine s, affine t] at he
    have zero : (s-t)*(statistic (cells 1) g - statistic (cells (-1)) g) = 0 := by
      linarith only [he]
    rw [sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr h))]

/-- Any sum of pair scores has the same expectation at the two endpoints. -/
theorem pair_scores (g h k : Bool → Bool → ℝ) :
    let f : Triple → ℝ := fun x => g x.1 x.2.1 + h x.2.1 x.2.2 + k x.2.2 x.1
    statistic (cells 1) f = statistic (cells (-1)) f := by
  simp [statistic, Fintype.sum_prod_type, Fintype.sum_bool, cells, table, odd]
  ring

/-- This identity for arbitrary g contains the full distribution of C. -/
theorem C_distribution (t : ℝ) (g : ℕ → ℝ) :
    statistic (cells t) (fun x => g (C x)) =
      ((1+t)*(g 3+3*g 8) + (1-t)*(3*g 5+g 12))/8 := by
  norm_num [statistic, Fintype.sum_prod_type, Fintype.sum_bool, cells, table, odd, C, radius]
  ring

def mean (w : Triple → ℝ) : ℝ := statistic w area

def variance (w : Triple → ℝ) : ℝ := statistic w (fun x => (area x - mean w)^2)

theorem mean_cells (t : ℝ) : mean (cells t) = 27*Real.sqrt 3/16 := by
  unfold mean area
  rw [C_distribution t (fun n => Real.sqrt 3 / 4 * n)]
  push_cast
  ring

theorem second_moment (t : ℝ) :
    statistic (cells t) (fun x => (area x)^2) = (2520-108*t)/256 := by
  unfold area
  rw [C_distribution t (fun n => (Real.sqrt 3 / 4 * n)^2)]
  push_cast
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [mul_pow, div_pow, h]
  ring

theorem variance_cells (t : ℝ) : variance (cells t) = (333-108*t)/256 := by
  unfold variance area
  rw [mean_cells, C_distribution t (fun n => (Real.sqrt 3 / 4 * n - 27*Real.sqrt 3/16)^2)]
  push_cast
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

theorem mean_of_uniform {w : Triple → ℝ} (h : uniform w) :
    mean w = 27*Real.sqrt 3/16 := by
  rw [reconstruct h, mean_cells]

theorem variance_of_uniform {w : Triple → ℝ} (h : uniform w) :
    variance w = (333-108*contrast w)/256 := by
  exact congrArg variance (reconstruct h) |>.trans (variance_cells _)

theorem square_recovers {u v : Triple → ℝ} (hu : uniform u) (hv : uniform v)
    (h : statistic u (fun x => (area x)^2) = statistic v (fun x => (area x)^2)) :
    u = v := by
  refine (one_statistic_iff (fun x => (area x)^2)).mpr ?_ u v hu hv h
  rw [second_moment, second_moment]
  norm_num

theorem variance_recovers {u v : Triple → ℝ} (hu : uniform u) (hv : uniform v) :
    variance u = variance v ↔ u = v := by
  refine ⟨fun h => ?_, congrArg variance⟩
  rw [variance_of_uniform hu, variance_of_uniform hv] at h
  have eq : contrast u = contrast v := by linarith only [h]
  exact (reconstruct hu).trans ((congrArg cells eq).trans (reconstruct hv).symm)

end
end R2D207.Triangles
