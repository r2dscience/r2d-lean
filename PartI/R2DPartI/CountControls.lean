import R2DPartI.TerminalPath
import R2DPartI.OpposedExchange

/-!
# What the numerical laws alone can force

One two-level record design. The controls select positive finite count
assignments before the tests are evaluated. There is one local two-leg
return type per upper comparison, two upper comparisons, and independent
domains for state occurrences, occupied places, leg completions, and
recurrence. No hypothesis of a minimum background, global state-only
background reading, or complete reverse coverage is imposed here.

The last test is ONLY terminal openness. This model does not decide
causation. The six tests are weaker than a fully specified physical model.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.CountControls
open Realization Returns TerminalOrientation

/-- At resolution n there are 2(n+1) positions in A and m times as
many in B. The same two native alternatives occur in each class.
The high context permits two extensions per B occurrence, of which
one or both may be expressed, and one per A occurrence. The return
context permits and expresses one for each. -/
structure Table where
  copies : ℕ
  slots : ℕ
  high : ℕ
  upper : ℕ
  growth : ℕ
  distinguish : Bool

def Valid (t : Table) :=
  (t.copies = 1 ∨ t.copies = 2) ∧ (t.slots = 1 ∨ t.slots = 2) ∧
  (t.high = 2 ∨ t.high = 4) ∧ (t.upper = 1 ∨ t.upper = 2) ∧
  (t.growth = 2 ∨ t.growth = 4)

def countA (n : ℕ) := 2 * (n+1)
def countB (t : Table) (n : ℕ) := countA n * t.copies
def tau (t : Table) (n : ℕ) := Real.log ((countB t n : ℝ) / countA n)
def occupied (t : Table) (n : ℕ) :=
  Real.log ((↑(countB t n * t.slots : ℕ) : ℝ) / countA n)

def P1 (t : Table) := ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m,
    Proportional (tau t n) 0 ε ∧ Proportional (-tau t n) 0 ε

def P2 (t : Table) := ∀ n, BiasedOccupancy (occupied t n) (tau t n) (Real.log 2) ∧
  BiasedOccupancy (-tau t n) (-tau t n) 0

/-- At split (1,1), the whole central class has four members.
Keeping those with the first position occupied in the first peer
gives two. There is one opposed leg. -/
def P3 (t : Table) := FiniteEfficiency (1 / t.high) 1 1

/-- Productive contribution zero, unit interval, and the log expansion
of two slots over one. The independently counted upper recurrences
per peer recurrence can be one or two. -/
def P4 (t : Table) := RecurrenceLaw (Real.log 2) 0 (Real.log 2) 1 t.upper 1

def background (t : Table) (j : ℕ) := t.growth ^ j

def P5 (t : Table) := ∀ j : Fin 2, SecondLaw
  (Real.log ((background t (j.val+1) : ℝ) / background t j.val)) (1 / t.high)

/-- A terminal label may distinguish or merge the two endpoints.
Both intermediate changes remain readable. -/
def terminal (z : Bool) : Path ℕ :=
  ⟨2,fun j => if z then j.val else j.val % 2, by cases z <;> decide⟩

def OpenTop (t : Table) := IsOpen (terminal t.distinguish)

theorem coordinates (t : Table) (n : ℕ) : tau t n = Real.log t.copies ∧
    occupied t n = Real.log ((t.copies : ℝ) * t.slots) := by
  have pos : 0 < (countA n : ℝ) := Nat.cast_pos.mpr (by unfold countA; omega)
  unfold tau occupied countB
  push_cast
  constructor
  · rw [mul_comm,mul_div_cancel_right₀ _ pos.ne']
  · rw [mul_assoc,mul_comm,mul_div_cancel_right₀ _ pos.ne']

theorem one_iff (t : Table) (h : Valid t) : P1 t ↔ t.copies = 1 := by
  constructor
  · intro p
    rcases h.1 with a|a
    · exact a
    have pos := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨m,b⟩ := p _ (half_pos pos)
    have e := (b m le_rfl).1
    rw [Proportional,(coordinates t m).1,a,sub_zero,Nat.cast_ofNat,abs_of_pos pos] at e
    linarith
  · intro eq ε he
    exact ⟨0,fun n _ => by simp [Proportional,(coordinates t n).1,eq,he.le]⟩

theorem two_iff (t : Table) (h : Valid t) : P2 t ↔ t.slots = 2 := by
  have p : (0 : ℝ) < t.copies := Nat.cast_pos.mpr (by rcases h.1 with e|e <;> omega)
  have q : (0 : ℝ) < t.slots := Nat.cast_pos.mpr (by rcases h.2.1 with e|e <;> omega)
  have e (n : ℕ) : occupied t n = tau t n + Real.log t.slots := by
    rw [(coordinates t n).2,(coordinates t n).1,Real.log_mul p.ne' q.ne']
  constructor
  · intro v
    have a := (v 0).1
    rw [BiasedOccupancy,e,add_right_inj] at a
    exact_mod_cast Real.log_injOn_pos q (by norm_num : (0 : ℝ) < 2) a
  · intro eq n
    simp [BiasedOccupancy,e,eq]

theorem three_iff (t : Table) (h : Valid t) : P3 t ↔ t.high = 4 := by
  rcases h.2.2.1 with e|e <;> norm_num [P3, FiniteEfficiency, factor,e]

theorem four_iff (t : Table) : P4 t ↔ t.upper = 1 := by
  have p := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  simp only [P4,RecurrenceLaw,zero_add,mul_one,Nat.cast_one,div_one]
  rw [← mul_one (Real.log 2)] -- normalize the left side for cancellation
  simp [p.ne']

theorem five_iff (t : Table) (h : Valid t) : P5 t ↔ t.growth = t.high := by
  have g : 0 < (t.growth : ℝ) := Nat.cast_pos.mpr (by rcases h.2.2.2.2 with e|e <;> omega)
  have h' : 0 < (t.high : ℝ) := Nat.cast_pos.mpr (by rcases h.2.2.1 with e|e <;> omega)
  have b (j : ℕ) : 0 < (background t j : ℝ) := by simp only [background,Nat.cast_pow]; positivity
  have atStep (j : ℕ) : (background t (j+1) : ℝ) / background t j = t.growth := by
    have eq : background t (j+1) = t.growth * background t j := pow_succ' _ _
    rw [eq,Nat.cast_mul,mul_div_cancel_right₀ _ (b j).ne']
  constructor
  · intro p
    have e := p 0
    rw [SecondLaw,atStep,one_div,Real.log_inv,neg_neg] at e
    exact_mod_cast Real.log_injOn_pos g h' e
  · intro p j
    rw [SecondLaw,atStep,p,one_div,Real.log_inv,neg_neg]

theorem open_iff (t : Table) : OpenTop t ↔ t.distinguish = true := by
  unfold OpenTop
  cases t.distinguish <;> simp [TerminalOrientation.IsOpen,finish,start,terminal]

/-- Every truth assignment occurs among these 64 raw tables.
No one test follows from the other five in this class. -/
theorem independent (a b c d e f : Bool) :
    ∃ t, Valid t ∧ (P1 t ↔ a = true) ∧ (P2 t ↔ b = true) ∧ (P3 t ↔ c = true) ∧
      (P4 t ↔ d = true) ∧ (P5 t ↔ e = true) ∧ (OpenTop t ↔ f = true) := by
  let t : Table := ⟨if a then 1 else 2, if b then 2 else 1, if c then 4 else 2,
    if d then 1 else 2, if e = c then 4 else 2, f⟩
  have ok : Valid t := by
    unfold Valid t
    simp only
    exact ⟨by split <;> simp,by split <;> simp,by split <;> simp,by split <;> simp,
      by split <;> simp⟩
  refine ⟨t,ok,?_⟩
  rw [one_iff t ok,two_iff t ok,three_iff t ok,four_iff t,five_iff t ok,open_iff]
  exact ⟨by cases a <;> simp [t],by cases b <;> simp [t],by cases c <;> simp [t],
    by cases d <;> simp [t],by cases c <;> cases e <;> simp [t],Iff.rfl⟩

end R2D.PartI.CountControls
