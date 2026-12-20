import R2DPartI.FiniteCuts

/-!
# Exact occupancy and asymptotic occurrence in one finite comparison

The possible pairs in a menu are independently specified occupied log
ratios and biases. A resolved record may use any one of them. Every
cut of a record is a permitted start. Unbounded continuation after each
block is an additional hypothesis. No distribution over records is used.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.PartI.ResolvedRecords
open ReplacementBalance ReturnCriterion Realization Convergence

def Fits (menu : Finset (ℝ × ℝ)) (t : ℝ) : Prop :=
  ∃ p ∈ menu, BiasedOccupancy p.1 t p.2

theorem isolated (menu : Finset (ℝ × ℝ)) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, Fits menu t → Proportional t s ε → t = s := by
  classical
  induction menu using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp [Fits]⟩
  | @insert p rest _ ih =>
    obtain ⟨ε,pos,h⟩ := ih
    let r := p.1 - p.2
    have step : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (|r - s| ≤ δ → r = s) := by
      by_cases eq : r = s
      · exact ⟨ε,pos,le_rfl,fun _ => eq⟩
      have a : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr eq)
      exact ⟨min ε (|r-s|/2), lt_min pos (by linarith), min_le_left _ _,
        fun e => False.elim (by linarith [e.trans (min_le_right _ _)])⟩
    obtain ⟨δ,dp,de,cut⟩ := step
    refine ⟨δ,dp,?_⟩
    rintro t ⟨q,mem,b⟩ small
    rcases Finset.mem_insert.mp mem with eq|old
    · subst q
      have e : t = r := by unfold BiasedOccupancy at b; unfold r; linarith
      subst t
      exact cut small
    · exact h t ⟨q,old,b⟩ (le_trans small de)

variable {B Q : Type} (Wi Wk : ℕ) (di dk : B → ℕ) (step : Q → B → Q → Prop)
  (menu : Finset (ℝ × ℝ))

def coord (i k : ℕ) := Real.log ((k : ℝ) / i)

def Available : Prop := ∃ n : ℕ, ∀ x xs y, Admitted step x xs y →
  n ≤ total di xs + total dk xs → Fits menu (coord (total di xs) (total dk xs))

def Extendible : Prop := ∀ x b y, step x b y → ∀ n : ℕ,
  ∃ xs z, Admitted step y xs z ∧ n ≤ total di xs + total dk xs

theorem coord_iff (hi : 0 < Wi) (hk : 0 < Wk) {i k : ℕ} (a : 0 < i) (b : 0 < k) :
    coord i k = coord Wi Wk ↔ gap Wi Wk i k = 0 := by
  have pi : (0 : ℝ) < i := Nat.cast_pos.mpr a
  have pk : (0 : ℝ) < k := Nat.cast_pos.mpr b
  have p : (0 : ℝ) < Wi := Nat.cast_pos.mpr hi
  have q : (0 : ℝ) < Wk := Nat.cast_pos.mpr hk
  have e : coord i k = coord Wi Wk ↔ (k : ℝ) / i = (Wk : ℝ) / Wi :=
    ⟨fun h => Real.log_injOn_pos (div_pos pk pi) (div_pos q p) h, congrArg Real.log⟩
  rw [e, div_eq_div_iff pi.ne' p.ne', mul_comm (k : ℝ), gap, sub_eq_zero]
  norm_cast

theorem exact_tail (hi : 0 < Wi) (hk : 0 < Wk)
    (p1 : UniformP1 Wi Wk di dk step) (p2 : Available di dk step menu) :
    ∃ n : ℕ, ∀ x xs y, Admitted step x xs y → n ≤ total di xs + total dk xs →
      discrepancy Wi Wk di dk xs = 0 ∧ Fits menu (coord Wi Wk) := by
  obtain ⟨ε,pos,h⟩ := isolated menu (coord Wi Wk)
  obtain ⟨l,f⟩ := p1 ε pos
  obtain ⟨m,g⟩ := p2
  refine ⟨max l m,?_⟩
  intro x xs y adm long
  obtain ⟨a,b,ok⟩ := f x xs y adm ((le_max_left _ _).trans long)
  have occ := g x xs y adm ((le_max_right _ _).trans long)
  have eq := h _ occ ok
  exact ⟨(coord_iff Wi Wk hi hk a b).mp eq, eq ▸ occ⟩

def Each : Prop := ∀ x b y, step x b y → gap Wi Wk (di b) (dk b) = 0

theorem all_records (each : Each Wi Wk di dk step) {x z : Q} {xs : List B}
    (a : Admitted step x xs z) : discrepancy Wi Wk di dk xs = 0 := by
  induction a with
  | nil => simp [discrepancy, gap, total]
  | @cons x y z b bs e _ ih =>
    rw [show b :: bs = [b] ++ bs from rfl, discrepancy_append, ih, add_zero]
    exact each x b y e

/-- This is feasibility with the supplied menu. It does not select the
physical reading. The nonempty edge and continuation assumptions ensure
arbitrarily large records and allow deletion of the initial block. -/
theorem joint_iff (hi : 0 < Wi) (hk : 0 < Wk)
    (live : Extendible di dk step) (edge : ∃ x b y, step x b y) :
    UniformP1 Wi Wk di dk step ∧ Available di dk step menu ↔
      Each Wi Wk di dk step ∧ Fits menu (coord Wi Wk) := by
  constructor
  · rintro ⟨p1,p2⟩
    obtain ⟨n,test⟩ := exact_tail Wi Wk di dk step menu hi hk p1 p2
    constructor
    · intro x b y e
      obtain ⟨xs,z,path,big⟩ := live x b y e n
      have endGap := (test y xs z path big).1
      have long : n ≤ total di (b :: xs) + total dk (b :: xs) := by
        simp only [total,List.map_cons,List.sum_cons] at *
        omega
      have both := (test x _ z (.cons e path) long).1
      rw [show b :: xs = [b] ++ xs from rfl, discrepancy_append, endGap, add_zero] at both
      simpa [discrepancy,total] using both
    · obtain ⟨x,b,y,e⟩ := edge
      obtain ⟨xs,z,path,big⟩ := live x b y e n
      exact (test y xs z path big).2
  · rintro ⟨each,fit⟩
    have all := fun x xs z (p : Admitted step x xs z) => all_records Wi Wk di dk step each p
    have unif := uniform_of_bounded Wi Wk di dk hi hk 0
      (fun x xs z p => by rw [all x xs z p,abs_zero])
    obtain ⟨n,h⟩ := unif 1 one_pos
    refine ⟨unif,n,?_⟩
    intro x xs z p big
    obtain ⟨a,b,_⟩ := h x xs z p big
    rw [(coord_iff Wi Wk hi hk a b).mpr (all x xs z p)]
    exact fit

/-- Two allowed blocks, one at each cut, have complementary discrepancies. -/
def swap (x b y : Bool) := b = x ∧ y = !x
def left (b : Bool) := if b then 2 else 1
def right (b : Bool) := if b then 1 else 2

theorem alternating : UniformP1 1 1 left right swap ∧ Extendible left right swap ∧
    ∀ m : Finset (ℝ × ℝ), ¬ Available left right swap m := by
  let φ : Bool → ℤ := fun x => if x then 1 else 0
  have g : ∀ x b y, swap x b y → gap 1 1 (left b) (right b) = φ y - φ x := by
    rintro x b y ⟨rfl,rfl⟩
    cases b <;> decide
  have one : UniformP1 1 1 left right swap :=
    (FiniteCuts.finite_iff 1 1 left right (step := swap) one_pos one_pos).mpr
      (fun _ _ p => balance_on_return 1 1 left right φ g p)
  have live : Extendible left right swap := by
    intro _ _ y _ n
    have h : Admitted swap y [y,!y] y := .cons ⟨rfl,rfl⟩ (.cons ⟨rfl,by simp⟩ (.nil _))
    have pos : 0 < total left [y,!y] + total right [y,!y] := by cases y <;> decide
    obtain ⟨bs,p,t⟩ := nonvacuous left right h pos n
    exact ⟨bs,y,p,t⟩
  refine ⟨one,live,?_⟩
  intro m h
  have q := ((joint_iff 1 1 left right swap m one_pos one_pos live
    ⟨false,false,true,rfl,rfl⟩).mp ⟨one,h⟩).1 false false true ⟨rfl,rfl⟩
  revert q
  decide

end R2D.PartI.ResolvedRecords
