/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

namespace R2D.Addendum232.Profiles


/-- Distinct codes in a list require at least as many entries as inputs. -/
theorem code_list_bound {D : Nat} (xs : List Nat) (code : Fin D → Nat)
    (mem : ∀ i, code i ∈ xs) (sep : ∀ i j, code i = code j → i = j) :
    D ≤ xs.length := by
  induction D generalizing xs with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    let last : Fin (D+1) := ⟨D, by omega⟩
    let lift : Fin D → Fin (D+1) := fun i => ⟨i.val, by omega⟩
    have avail : ∀ i, code (lift i) ∈ xs.erase (code last) := by
      intro i
      have ne : code (lift i) ≠ code last := by
        intro eq
        have e : i.val = D := congrArg Fin.val (sep _ _ eq)
        omega
      exact (List.mem_erase_of_ne ne).mpr (mem _)
    have bound := ih _ (fun i => code (lift i)) avail
      (fun _ _ e => Fin.ext (congrArg (fun i : Fin (D+1) => i.val) (sep _ _ e)))
    rw [List.length_erase_of_mem (mem last)] at bound
    have := List.length_pos_of_mem (mem last)
    omega

/-- For one fixed renewal label, each required answer must admit a distinct
pair of a mark and a supplemental label. Every assignment is permitted.
The code need not occupy all available pairs. -/
theorem alphabet_iff {D n c : Nat} (pc : 0 < c) :
    (∃ code : Fin D → Fin n × Fin c, ∀ i j, code i = code j → i = j) ↔
    D ≤ n*c := by
  constructor
  · rintro ⟨code, sep⟩
    let pack := fun i => (code i).2.val + (code i).1.val*c
    have bound : ∀ i, pack i ∈ List.range (n*c) := by
      intro i
      apply List.mem_range.mpr
      calc
        pack i < c + (code i).1.val*c :=
          Nat.add_lt_add_right (code i).2.isLt _
        _ = ((code i).1.val+1)*c := by rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ n*c := Nat.mul_le_mul_right c (code i).1.isLt
    have unique : ∀ i j, pack i = pack j → i = j := by
      intro i j eq
      apply sep
      apply Prod.ext
      · apply Fin.ext
        have e := congrArg (fun x => x / c) eq
        simpa only [pack, Nat.add_mul_div_right _ _ pc, Nat.div_eq_of_lt (code i).2.isLt,
          Nat.div_eq_of_lt (code j).2.isLt, Nat.zero_add] using e
      · apply Fin.ext
        have e := congrArg (fun x => x % c) eq
        simpa only [pack, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (code i).2.isLt,
          Nat.mod_eq_of_lt (code j).2.isLt] using e
    simpa using code_list_bound _ pack bound unique
  · intro fits
    refine ⟨fun i => (⟨i.val / c, (Nat.div_lt_iff_lt_mul pc).mpr
      (Nat.lt_of_lt_of_le i.isLt fits)⟩, ⟨i.val % c, Nat.mod_lt _ pc⟩), ?_⟩
    intro i j eq
    have e := congrArg (fun x : Fin n × Fin c => x.2.val + c*x.1.val) eq
    apply Fin.ext
    simpa only [Nat.mod_add_div] using e


/-- For a given comparison, equality of its reports guarantees equality
of the required answers to every allowed completion test. -/
def Suffices {X R Z A : Type} (readout : X → R) (test : X → Z → A) : Prop :=
  ∀ x y, readout x = readout y → ∀ z, test x z = test y z

/-- Appending a deterministic function of an existing reading preserves
exactly the same distinctions. The reading may be an entire trajectory. -/
theorem redundant_readout {X R S Z A : Type}
    (b : X → R) (f : R → S) (test : X → Z → A) :
    Suffices (fun x => (b x, f (b x))) test ↔ Suffices b test := by
  constructor
  · intro h x y eq
    exact h x y (by simp only [eq])
  · intro h x y eq
    exact h x y (congrArg Prod.fst eq)

/-- A and B reach the same background but complete four or five returns
after the same further A. False labels A, true labels B. -/
def returns (passage : Bool) : Nat := if passage then 3 else 2

def five (p z : Bool) := decide (returns p + returns z = 5)

theorem five_returns (f : Nat → Nat) :
    ¬ Suffices (fun _ : Bool => (80, f 80)) five := by
  intro h
  have bad := h false true rfl false
  revert bad
  decide

/-- A proposed ending is indexed by its unique compatible opening.
The index z denotes the ending paired with opening z. -/
def completes {D : Nat} (p z : Fin D) := decide (p = z)

theorem full_test {D : Nat} {R : Type} (report : Fin D → R) :
    Suffices report completes ↔ ∀ p q, report p = report q → p = q := by
  constructor
  · intro h p q e
    have v := h p q e p
    simp [completes] at v
    exact v.symm
  · intro h p q e z
    rw [h p q e]

theorem capacity {D n c : Nat} (hc : 0 < c) :
    (∃ report : Fin D → Fin n × Fin c, Suffices report completes) ↔ D ≤ n*c := by
  simp only [full_test]
  exact alphabet_iff hc

/-- No uniformly bounded collection of complete responses can satisfy
all block widths when the other readings are common to the block. -/
theorem eventually_impossible (n c : Nat) (hc : 0 < c) :
    ∃ m, ¬ ∃ report : Fin (2^m) → Fin n × Fin c, Suffices report completes := by
  exact ⟨n*c, fun h => Nat.not_le_of_gt Nat.lt_two_pow_self ((capacity hc).mp h)⟩

/-- One available mark among n. -/
theorem address_iff (m n : Nat) :
    (∃ report : Fin (2^m) → Fin n × Fin 1, Suffices report completes) ↔ 2^m ≤ n := by
  rw [capacity (by decide : 0 < 1), Nat.mul_one]

/-- The independently allowed binary configurations of n positions
are numbered from 0 through 2^n - 1. -/
theorem configuration_iff (m n : Nat) :
    (∃ report : Fin (2^m) → Fin (2^n) × Fin 1, Suffices report completes) ↔ m ≤ n := by
  rw [address_iff, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

theorem one_mark_auxiliary (m : Nat) :
    ∃ report : Fin (2^m) → Fin 1 × Fin (2^m), Suffices report completes := by
  apply (capacity (Nat.pow_pos (by decide : 0 < 2))).mpr
  simp

/-- A read is sufficient precisely when there is a decoder on its
attained values. This formulation also allows the empty domain. -/
theorem decoder_iff {X R Z A : Type} (r : X → R) (p : X → Z → A) :
    Suffices r p ↔
    ∃ g : {u : R // ∃ x, r x = u} → Z → A,
      ∀ x z, g ⟨r x, x, rfl⟩ z = p x z := by
  constructor
  · intro h
    refine ⟨fun u => p (Classical.choose u.property), ?_⟩
    intro x z
    let u : {v : R // ∃ y, r y = v} := ⟨r x, x, rfl⟩
    exact h _ x (Classical.choose_spec u.property) z
  · rintro ⟨g, hg⟩ x y eq z
    rw [← hg x z, ← hg y z]
    exact congrArg (fun u => g u z) (Subtype.ext eq)

/-- d numbers the distinct response rows for one fixed other record.
Every assignment to K eligible reports is allowed. -/
theorem profile_bound {X Z A : Type} {D K : Nat} (p : X → Z → A)
    (d : X → Fin D) (onto : ∀ i, ∃ x, d x = i)
    (rows : ∀ x y, d x = d y ↔ ∀ z, p x z = p y z) :
    (∃ report : X → Fin K, Suffices report p) ↔ D ≤ K := by
  constructor
  · rintro ⟨r,h⟩
    let rep := fun i => Classical.choose (onto i)
    have hr : ∀ i, d (rep i) = i := fun i => Classical.choose_spec (onto i)
    have diff : ∀ i j, (r (rep i)).val = (r (rep j)).val → i = j := by
      intro i j eq
      have same := (rows (rep i) (rep j)).2 (h _ _ (Fin.ext eq))
      rwa [hr,hr] at same
    simpa using code_list_bound (List.range K) (fun i => (r (rep i)).val)
      (fun i => List.mem_range.mpr (r (rep i)).isLt) diff
  · intro h
    refine ⟨fun x => ⟨(d x).val, Nat.lt_of_lt_of_le (d x).isLt h⟩, ?_⟩
    intro x y eq
    exact (rows x y).1 (Fin.ext (congrArg (fun j : Fin K => j.val) eq))

end R2D.Addendum232.Profiles
