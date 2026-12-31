import R2D.Frobenius
import R2D.LocalFactors
import R2D.Records

/-! A common update, exact local factors, and the binary reference labels. -/
namespace R2D.Addendum259.Bridge
open Enclosure Reference Records Local

def arithmetic (n : Nat) (s : State) : Int × Int :=
  switches (FF.decode (iter FF.pairStep n (FF.encode s)))

theorem both_readings (n : Nat) (s : State) :
    iter flip n (switches s) = arithmetic n s := by
  rw [← physical_trace, arithmetic, FF.all_steps, FF.decode_encode]

/-- Starting from any jointly exhaustive, separating pair of readings. -/
theorem joint_transport {X : Type} (p : Readings X) (g : X → X)
    (fixed : ∀ x, p.first (g x) = p.first x) (moves : ∀ x, g x ≠ x)
    (n : Nat) (x : X) :
    switches (address p (iter g n x)) = iter flip n (switches (address p x)) ∧
    FF.encode (address p (iter g n x)) = iter FF.pairStep n (FF.encode (address p x)) := by
  rw [all_depths p g fixed moves, physical_trace, FF.all_steps]
  exact ⟨rfl,rfl⟩

theorem two_signals (n : Nat) :
    iter flip n (switches A) = (chi8 (7^n), chi12 (7^n)) ∧
    arithmetic n A = (chi8 (7^n), chi12 (7^n)) := by
  have h : switches (iter step n A) = (chi8 (7^n), chi12 (7^n)) :=
    Prod.ext (signal_coefficients n).1 (signal_coefficients n).2
  rw [physical_trace] at h
  exact ⟨h,(both_readings n A).symm.trans h⟩

def returns (f : Bool → Bool) (n : Nat) : Int :=
  (([false,true].filter (fun b => iter f n b == b)).length : Int)

theorem iter_id (n : Nat) (a : Bool) : iter id n a = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem opposite_iterations (n : Nat) :
    iter Bool.not n true = !(iter Bool.not n false) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Bool.not ih

/-- The nonconstant mode is the fixed-class count less the constant mode. -/
theorem trace_from_returns (n : Nat) :
    returns id n - 1 = chi8 (7^n) ∧ returns Bool.not n - 1 = chi12 (7^n) := by
  rw [← (signal_coefficients n).1, ← (signal_coefficients n).2]
  have r : row (iter step n A) = iter id n false :=
    transport step id row (fun _ => rfl) n A
  have c : col (iter step n A) = iter Bool.not n false :=
    transport step Bool.not col (fun _ => rfl) n A
  rw [r,c]
  simp only [returns,List.filter_cons,List.filter_nil,iter_id,opposite_iterations]
  cases iter Bool.not n false <;> decide

def chi24 (n : Nat) := chi8 n * chi12 n

theorem product_table (m n : Nat) : chi24 (m*n) = chi24 m * chi24 n := by
  unfold chi24
  rw [chi8_mul,chi12_mul]
  ac_rfl

theorem same_local (n : Nat) :
    sign (history diag A n) = chi24 (7^n) ∧ chi24 (7^n) = chi12 (7^n) := by
  have h : chi8 (7^n) = 1 := by
    rw [(seven_powers n).1]
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ,ih]; rfl
  unfold history chi24
  rw [product, (signal_coefficients n).1,(signal_coefficients n).2,h,Int.one_mul]
  exact ⟨rfl,rfl⟩

theorem third_factor :
    convolution (denominator (-1)) (fun n => sign (history diag A n)) = unitSeries :=
  (inverse_iff _ _).mpr fun n =>
    ((same_local n).1.trans (same_local n).2).trans (seven_powers n).2

def count5 (a : Nat) : Int :=
  (((List.finRange 5).filter (fun x => x.val * x.val % 5 == a % 5)).length : Int)

theorem five :
    chi8 5 = -1 ∧ chi12 5 = -1 ∧ chi24 5 = 1 ∧
    count5 2 - 1 = chi8 5 ∧ count5 3 - 1 = chi12 5 ∧ count5 6 - 1 = chi24 5 := by decide

theorem other_prime :
    convolution (denominator (-1)) (fun n => chi12 (5^n)) = unitSeries ∧
    convolution (denominator 1) (fun n => chi24 (5^n)) = unitSeries := by
  constructor
  · apply (inverse_iff _ _).mpr
    intro n
    rw [char_power _ (by decide) chi12_mul, five.2.1]
  · apply (inverse_iff _ _).mpr
    intro n
    rw [char_power _ (by decide) product_table, five.2.2.1]

/-- The labels in the binary residue reference at n = 2, t = 1. -/
def label (s : State) : Fin 4 :=
  ⟨2 * (row s).toNat + (col s).toNat, by
    cases row s <;> cases col s <;> decide⟩

def readLabel (z : Fin 4) : State := (z.val / 2 == 1, z.val % 2 == 1)

theorem label_read : ∀ z, label (readLabel z) = z := by decide

theorem read_label (s : State) : readLabel (label s) = s := by
  obtain ⟨u,v⟩ := s
  cases u <;> cases v <;> rfl

theorem quotient_remainder (s : State) :
    (label s).val / 2 = (row s).toNat ∧ (label s).val % 2 = (col s).toNat ∧
    (label (swap B C s)).val / 2 = (col s).toNat ∧
    (label (swap B C s)).val % 2 = (row s).toNat := by
  obtain ⟨u,v⟩ := s
  cases u <;> cases v <;> decide

end R2D.Addendum259.Bridge
