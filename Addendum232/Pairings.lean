/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Catalogue
import Renewals
import Profiles

namespace R2D.Addendum232.Pairings
open R2D.Addendum232.Renewals R2D.Addendum232.Profiles R2D.Addendum232.Catalogue


/-- A proposed ending is the digitwise complement of the opening.
The only answer delivered by the larger test is yes or no. -/
def opp (p : List Bool) := p.map Bool.not
def closes (x : State) (z : List Bool) :=
  decide (z = opp x.w.tail.dropLast)

theorem double_opp (p : List Bool) : opp (opp p) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [opp] at ih ⊢; exact ih

theorem separates (p q : List Bool) :
    closes (endpoint q) (opp p) = true ↔ p = q := by
  unfold closes
  rw [recover_word, decide_eq_true_eq]
  constructor
  · intro h
    simpa only [double_opp] using congrArg opp h
  · intro h
    exact congrArg opp h

theorem current_insufficient (p q : List Bool) (ne : p ≠ q) :
    expose (endpoint p) = expose (endpoint q) ∧
    (∀ us, report (endpoint p) us = report (endpoint q) us) ∧
    closes (endpoint p) (opp p) ≠ closes (endpoint q) (opp p) := by
  refine ⟨(endpoint_exposed p).trans (endpoint_exposed q).symm, common_future p q, ?_⟩
  rw [(separates p p).mpr rfl]
  intro e
  exact ne ((separates p q).mp e.symm)

/-- When the width is fixed, even the trajectory of background counts
is the same. Adding any function of that trajectory cannot supply p. -/
def path (p : List Bool) :=
  (List.range ((inputsFor p).length+1)).map bg

theorem full_path_obstruction {R : Type} (f : List Nat → R)
    (p q : List Bool) (h : p.length = q.length) (ne : p ≠ q) :
    (path p, f (path p), expose (endpoint p)) =
    (path q, f (path q), expose (endpoint q)) ∧
    closes (endpoint p) (opp p) ≠ closes (endpoint q) (opp p) := by
  have he : path p = path q := by simp only [path, input_length, h]
  exact ⟨by rw [he, endpoint_exposed, endpoint_exposed], (current_insufficient p q ne).2.2⟩

/-- Actual comparison on m-digit openings. An ending has the same
length and is indexed here by the opening it completes. -/
def paired {m : Nat} (i j : Fin (2^m)) :=
  closes (endpoint (decode i)) (opp (decode j))

theorem paired_iff {m : Nat} (i j : Fin (2^m)) :
    paired i j = true ↔ i = j := by
  rw [paired, separates]
  constructor
  · intro e
    have u := congrArg value e
    have recov (k : Fin (2^m)) : value (decode k) = k.val :=
      congrArg Fin.val (encode_decode k)
    rw [recov, recov] at u
    exact Fin.ext u.symm
  · intro e
    rw [e]

theorem paired_eq {m : Nat} : (paired (m := m)) = completes := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [paired_iff, completes, decide_eq_true_eq]

theorem distinct_rows {m : Nat} {R : Type} (r : Fin (2^m) → R) :
    Suffices r paired ↔ ∀ i j, r i = r j → i = j := by
  rw [paired_eq, full_test]

/-- Matching status of the actual opening words, with K available
reports and a supplementary reading taking at most c values. -/
theorem paired_capacity (m K c : Nat) (hc : 0 < c) :
    (∃ r : Fin (2^m) → Fin K × Fin c, Suffices r paired) ↔ 2^m ≤ K*c := by
  rw [paired_eq, capacity hc]

theorem selected_mark (m n : Nat) :
    (∃ r : Fin (2^m) → Fin n, Suffices r paired) ↔ 2^m ≤ n := by
  apply profile_bound paired id (fun i => ⟨i,rfl⟩)
  intro i j
  constructor
  · intro eq
    change i = j at eq
    rw [eq]
    exact fun _ => rfl
  · intro h
    exact (paired_iff i j).1 ((h j).trans ((paired_iff j j).2 rfl))

/-- The report is a binary pattern on n labelled positions, with no
external storage. Number patterns using the proved inverse maps. -/
theorem binary_pattern (m n : Nat) :
    (∃ r : Fin (2^m) → List Bool, (∀ i, (r i).length = n) ∧ Suffices r paired) ↔
    m ≤ n := by
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2), ← selected_mark]
  constructor
  · rintro ⟨r,len,s⟩
    refine ⟨fun i => encode n (r i) (len i), ?_⟩
    intro i j eq
    have er := congrArg (decode (m:=n)) eq
    simp only [decode_encode] at er
    exact s i j er
  · rintro ⟨r,s⟩
    refine ⟨fun i => decode (r i), fun i => decode_length _, ?_⟩
    intro i j eq
    have er : value (decode (r i)) = value (decode (r j)) := congrArg value eq
    have recov (k : Fin (2^n)) : value (decode k) = k.val :=
      congrArg Fin.val (encode_decode k)
    rw [recov, recov] at er
    exact s i j (Fin.ext er)

theorem word_suffices (m : Nat) :
    Suffices (fun i : Fin (2^m) => (endpoint (decode i)).w) paired := by
  intro i j h z
  simp only [paired, closes, h]

end R2D.Addendum232.Pairings
