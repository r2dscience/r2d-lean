/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
At a common background a midpoint label must suffice for every continuation.
A word uses false for A and true for B. The label need only support one
yes/no test at the far boundary. No transition rule is imposed in the lower
bound. The matching upper bound uses a single register at every step.
-/
namespace R2D229.Decisions

def copies : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then 1 else 0) + copies xs

def tally (p q : Nat) : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then q else p) + tally p q xs

theorem copies_append (u v : List Bool) : copies (u ++ v) = copies u + copies v := by
  induction u with
  | nil => simp [copies]
  | cons x xs ih => simp [copies, ih, Nat.add_assoc]

theorem copies_bound (u : List Bool) : copies u ≤ u.length := by
  induction u with
  | nil => simp [copies]
  | cons x xs ih => cases x <;> simp [copies] <;> omega

theorem replicated (n : Nat) (b : Bool) :
    copies (List.replicate n b) = if b then n else 0 := by
  induction n with
  | zero => simp [copies]
  | succ n ih => cases b <;> simp [List.replicate_succ, copies, ih, Nat.add_comm]

def word (m j : Nat) := List.replicate j true ++ List.replicate (m-j) false

theorem word_length {m j : Nat} (hj : j ≤ m) : (word m j).length = m := by
  simp [word]
  omega

theorem word_copies (m j : Nat) : copies (word m j) = j := by
  simp [word, copies_append, replicated]

theorem tally_formula {p q : Nat} (h : p ≤ q) (u : List Bool) :
    tally p q u = u.length * p + copies u * (q - p) := by
  induction u with
  | nil => simp [copies, tally]
  | cons x xs ih => cases x <;> simp [tally, copies, ih, Nat.add_mul] <;> omega

theorem target_iff {p q m : Nat} (h : p < q) {u : List Bool} (hu : u.length = 2*m) :
    tally p q u = m * (p + q) ↔ copies u = m := by
  have e : m * (p + q) = (2*m)*p + m*(q-p) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm 2 m p, ← Nat.mul_add]
    congr 1
    omega
  rw [tally_formula (Nat.le_of_lt h), hu, e, Nat.add_left_cancel_iff]
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega), fun a => by rw [a]⟩

theorem continuation_iff {p q m j : Nat} (h : p < q) (hj : j ≤ m)
    {u : List Bool} (hu : u.length = m) :
    tally p q (u ++ word m (m-j)) = m*(p+q) ↔ copies u = j := by
  have len : (u ++ word m (m-j)).length = 2*m := by
    rw [List.length_append, hu, word_length (Nat.sub_le _ _)]
    omega
  rw [target_iff h len, copies_append, word_copies]
  omega

-- Completion equivalence classes are exactly the B counts.
theorem same_completions_iff {p q m : Nat} (h : p < q) {u v : List Bool}
    (hu : u.length = m) (hv : v.length = m) :
    (∀ w : List Bool, w.length = m →
      (tally p q (u ++ w) = m*(p+q) ↔ tally p q (v ++ w) = m*(p+q))) ↔
      copies u = copies v := by
  constructor
  · intro test
    have j := copies_bound v
    rw [hv] at j
    have e := test (word m (m - copies v)) (word_length (Nat.sub_le _ _))
    rw [continuation_iff h j hu, continuation_iff h j hv] at e
    exact e.mpr rfl
  · intro eq w _
    rw [tally_formula (Nat.le_of_lt h), tally_formula (Nat.le_of_lt h),
      List.length_append, List.length_append, hu, hv, copies_append, copies_append, eq]

-- Finite pigeonhole principle in interval form, as in Addendum 225.
theorem range_bound {K M : Nat} (g : Nat → Nat)
    (bound : ∀ i, i < K → g i < M)
    (sep : ∀ i j, i < K → j < K → g i = g j → i = j) :
    K ≤ M := by
  induction M generalizing K g with
  | zero =>
    by_cases h : 0 < K
    · have := bound 0 h
      omega
    · omega
  | succ m ih =>
    cases K with
    | zero => omega
    | succ k =>
      -- Delete the last input. Its former output is now available to
      -- replace m on the remaining inputs whenever that is needed.
      let h (i : Nat) := if g i = m then g k else g i
      have free (i : Nat) (hi : i < k) : g i ≠ g k := by
        intro e
        have := sep i k (by omega) (by omega) e
        omega
      have small (i : Nat) (hi : i < k) : h i < m := by
        have := free i hi
        have u := bound i (by omega)
        have v := bound k (by omega)
        unfold h
        split <;> omega
      have keep (i j : Nat) (hi : i < k) (hj : j < k) (e : h i = h j) :
          i = j := by
        apply sep i j (by omega) (by omega)
        have x := free i hi
        have y := free j hj
        unfold h at e
        split at e <;> split at e <;> omega
      exact Nat.succ_le_succ (ih h small keep)

def CanDecide (m p q K : Nat) : Prop :=
  ∃ (code : List Bool → Nat) (answer : Nat → List Bool → Prop),
    (∀ u : List Bool, u.length = m → code u < K) ∧
    ∀ u v : List Bool, u.length = m → v.length = m →
      (answer (code u) v ↔ tally p q (u ++ v) = m*(p+q))

theorem necessary {m p q K : Nat} (h : p < q) (spec : CanDecide m p q K) :
    m + 1 ≤ K := by
  obtain ⟨code, answer, small, correct⟩ := spec
  apply range_bound (fun j => code (word m j))
  · intro j hj
    exact small _ (word_length (by omega))
  · intro i j hi hj eq
    have ui := word_length (m := m) (j := i) (by omega)
    have uj := word_length (m := m) (j := j) (by omega)
    change code (word m i) = code (word m j) at eq
    have same := (same_completions_iff h ui uj).mp
    rw [word_copies, word_copies] at same
    apply same
    intro w hw
    rw [← correct _ _ ui hw, ← correct _ _ uj hw, eq]

def register (m : Nat) (u : List Bool) := copies u % (m+1)

theorem register_update (m : Nat) (u : List Bool) (b : Bool) :
    register m (u ++ [b]) = (register m u + (if b then 1 else 0)) % (m+1) := by
  simp [register, copies_append, copies, Nat.mod_add_mod]

theorem register_bound (m : Nat) (u : List Bool) : register m u < m + 1 :=
  Nat.mod_lt _ (Nat.succ_pos m)

theorem residue_iff {n m : Nat} (hn : n ≤ 2*m) :
    n % (m+1) = m ↔ n = m := by
  by_cases s : n < m+1
  · rw [Nat.mod_eq_of_lt s]
  · rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ n),
      Nat.mod_eq_of_lt (by omega : n-(m+1) < m+1)]
    omega

def update (m a : Nat) (b : Bool) := (a + (if b then 1 else 0)) % (m+1)

theorem scan (m : Nat) (u v : List Bool) :
    v.foldl (update m) (register m u) = register m (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons b v ih =>
    rw [List.foldl_cons]
    have step : update m (register m u) b = register m (u ++ [b]) :=
      (register_update m u b).symm
    rw [step, ih, List.append_assoc]
    rfl

theorem final_test {p q m : Nat} (h : p < q) {u : List Bool} (hu : u.length = 2*m) :
    u.foldl (update m) 0 = m ↔ tally p q u = m*(p+q) := by
  have full := scan m [] u
  have e : register m [] = 0 := by simp [register, copies]
  rw [e, List.nil_append] at full
  have bound := copies_bound u
  rw [hu] at bound
  rw [full, register, residue_iff bound, target_iff h hu]

theorem sufficient {m p q K : Nat} (h : p < q) (hk : m + 1 ≤ K) :
    CanDecide m p q K := by
  refine ⟨register m, fun a v => (a + copies v) % (m+1) = m,
    fun u _ => Nat.lt_of_lt_of_le (register_bound m u) hk, ?_⟩
  intro u v hu hv
  have len : (u ++ v).length = 2*m := by rw [List.length_append, hu, hv]; omega
  have e := copies_bound (u ++ v)
  rw [len, copies_append] at e
  dsimp only
  rw [target_iff h len, copies_append, register, Nat.mod_add_mod, residue_iff e]

theorem sharp_decision_bound {m p q K : Nat} (h : p < q) :
    CanDecide m p q K ↔ m + 1 ≤ K :=
  ⟨necessary h, sufficient h⟩

end R2D229.Decisions
