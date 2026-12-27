import Std

/-!
R²D Addendum 216. A certificate of the whole rule.

A question returns a Boolean and resets. The lower bound concerns the list on
the actual path, so a procedure may have chosen questions using prior replies.
The concrete rows and private extensions are enumerated in certificate.py.
-/

namespace R2D216.Certificate

variable {Q : Type} {W : Type}

/-- Each question can separate at most one indexed alternative from the true
oracle. The list of questions used to separate them all has at least n entries.
Occurrences are counted, so repeated queries also cost one. -/
theorem transcript_lower_bound (actual : Q → Bool) (alternate : Nat → Q → Bool)
    (n : Nat) (asked : List Q)
    (privateChanges : ∀ q i j, i < n → j < n →
      alternate i q ≠ actual q → alternate j q ≠ actual q → i = j)
    (separates : ∀ i, i < n → ∃ q ∈ asked, alternate i q ≠ actual q) :
    n ≤ asked.length := by
  induction n generalizing asked with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨q, hq, change⟩ := separates n (Nat.lt_succ_self n)
    obtain ⟨left, right, eq⟩ := List.mem_iff_append.mp hq
    subst asked
    have smaller : n ≤ (left ++ right).length := by
      apply ih
      · intro t i j hi hj
        exact privateChanges t i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
      · intro i hi
        obtain ⟨t, ht, diff⟩ := separates i (Nat.lt_succ_of_lt hi)
        refine ⟨t, ?_, diff⟩
        rw [List.mem_append, List.mem_cons] at ht
        rw [List.mem_append]
        rcases ht with h | h | h
        · exact Or.inl h
        · subst t
          have bad := privateChanges q i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n)
            diff change
          omega
        · exact Or.inr h
    simp only [List.length_append, List.length_cons] at smaller ⊢
    omega

/-- A partial query succeeds when an admitted full row contains it. -/
def CanComplete (contains : Q → W → Prop) (admitted : W → Prop) (q : Q) : Prop :=
  ∃ w, admitted w ∧ contains q w

/-- A full request that specifies row w can only be completed by w. If each
good row has been tested successfully, and every other row contains a tested
negative request, the tested rule agrees exactly with the good rows. -/
theorem certificate_suffices (contains : Q → W → Prop) (full : W → Q)
    (exactFull : ∀ w v, contains (full w) v ↔ v = w)
    (good admitted : W → Prop) (negatives : List Q)
    (covered : ∀ w, ¬ good w → ∃ q ∈ negatives, contains q w)
    (yes : ∀ w, good w → CanComplete contains admitted (full w))
    (no : ∀ q ∈ negatives, ¬ CanComplete contains admitted q) :
    ∀ w, admitted w ↔ good w := by
  intro w
  constructor
  · intro a
    by_cases h : good w
    · exact h
    · obtain ⟨q, hq, found⟩ := covered w h
      exact (no q hq ⟨w, a, found⟩).elim
  · intro g
    obtain ⟨v, av, eq⟩ := yes w g
    exact (exactFull w v).mp eq ▸ av

/-- Single-row edits yield disjoint changes. A YES can be overturned only by
deleting its sole supporting row. For a NO, pick a minimal rejected part. Any
row that makes the query succeed must contain that part. Among the selected
outside rows, each such part occurs in at most one row. -/
theorem one_row_bound (contains : Q → W → Prop) (good : W → Prop)
    (actual : Q → Bool) (alternate : Nat → Q → Bool)
    (edited : Nat → W → Prop) (witness : Nat → W) (minimal : Q → Prop)
    (n : Nat) (asked : List Q)
    (trueReply : ∀ q, actual q = true ↔ CanComplete contains good q)
    (altReply : ∀ i, i < n → ∀ q, alternate i q = true ↔ CanComplete contains (edited i) q)
    (single : ∀ i, i < n → ∀ w, w ≠ witness i → (edited i w ↔ good w))
    (distinct : ∀ i j, i < n → j < n → witness i = witness j → i = j)
    (hasPart : ∀ q, ¬ CanComplete contains good q →
      ∃ p, minimal p ∧ ∀ w, contains q w → contains p w)
    (exclusive : ∀ p, minimal p → ∀ i j, i < n → j < n →
      ¬ good (witness i) → ¬ good (witness j) →
      contains p (witness i) → contains p (witness j) → i = j)
    (separates : ∀ i, i < n → ∃ q ∈ asked, alternate i q ≠ actual q) :
    n ≤ asked.length := by
  refine transcript_lower_bound actual alternate n asked ?_ separates
  intro q i j hi hj di dj
  cases reply : actual q with
  | true =>
    obtain ⟨w, gw, cw⟩ := (trueReply q).mp reply
    have unique (k : Nat) (hk : k < n) (diff : alternate k q ≠ actual q) :
        w = witness k := by
      by_cases other : w = witness k
      · exact other
      exact False.elim <| diff (((altReply k hk q).mpr
        ⟨w, (single k hk w other).mpr gw, cw⟩).trans reply.symm)
    exact distinct i j hi hj ((unique i hi di).symm.trans (unique j hj dj))
  | false =>
    have no : ¬ CanComplete contains good q := by
      intro yes
      exact Bool.false_ne_true (reply.symm.trans ((trueReply q).mpr yes))
    obtain ⟨p, mp, part⟩ := hasPart q no
    have added (k : Nat) (hk : k < n) (diff : alternate k q ≠ actual q) :
        ¬ good (witness k) ∧ contains p (witness k) := by
      rw [reply] at diff
      have ok : alternate k q = true := by
        cases h : alternate k q with
        | true => rfl
        | false => exact (diff h).elim
      obtain ⟨w, ew, cw⟩ := (altReply k hk q).mp ok
      have ng : ¬ good w := fun g => no ⟨w, g, cw⟩
      have eq : w = witness k := by
        by_cases other : w = witness k
        · exact other
        exact False.elim <| ng ((single k hk w other).mp ew)
      rw [← eq]
      exact ⟨ng, part w cw⟩
    obtain ⟨ngi, ci⟩ := added i hi di
    obtain ⟨ngj, cj⟩ := added j hj dj
    exact exclusive p mp i j hi hj ngi ngj ci cj

end R2D216.Certificate
