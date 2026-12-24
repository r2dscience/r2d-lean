import R2D201.Conflict

/-!
# Addendum 201, Theorem 1 — attainment at every size

Use a chain of n−1 agreements with one closing disagreement.  The q-th
coloring changes color only after q in the linear order.  For the last
value of q, the coloring is constant and the closing answer fails.
-/

namespace R2D201.Conflict

variable {n : ℕ}

private def next (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

private theorem next_val (hn : 3 ≤ n) (i : Fin n) :
    (next hn i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold next; split <;> rfl

/-- The example uses all n pairs, counting either order of a pair just once. -/
def chainTable (hn : 3 ≤ n) : Table (Fin n) (Fin n) where
  left := id
  right := next hn
  target i := if i.val + 1 < n then 0 else 1
  distinct i := by
    intro h
    have hv := congrArg Fin.val h
    rw [next_val] at hv
    simp only [id_eq] at hv
    split at hv <;> omega
  simple i j h := by
    rcases h with h | ⟨h1,h2⟩
    · exact h.1
    · have hv := congrArg Fin.val h1
      have hw := congrArg Fin.val h2
      simp only [id_eq,next_val] at hv hw
      split at hv <;> split at hw <;> omega

/-- One representative per possible exceptional pair. -/
def chainColor (q v : Fin n) : Bit := if q.val < v.val then 1 else 0

theorem chain_conflict (hn : 3 ≤ n) : (chainTable hn).inconsistent := by
  rintro ⟨x,hx⟩
  let zero : Fin n := ⟨0,by omega⟩
  have hz : zero.val = 0 := rfl
  have hstep (i : Fin n) : x i + x (next hn i) =
      if i.val + 1 < n then 0 else 1 := hx i
  have both (a b : Bit) : a + b = 0 ↔ a = b := by revert a b; decide
  have hsame (k : ℕ) (hk : k < n) : x ⟨k,hk⟩ = x zero := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have h := hstep ⟨k,hk'⟩
      have hsucc : next hn ⟨k,hk'⟩ = ⟨k+1,hk⟩ := by
        apply Fin.ext; rw [next_val]; simp [hk]
      rw [hsucc, if_pos hk, both] at h
      exact h.symm.trans (ih hk')
  let last : Fin n := ⟨n-1,by omega⟩
  have hl : ¬ last.val + 1 < n := by dsimp [last]; omega
  have hlast : next hn last = zero := by
    apply Fin.ext; rw [next_val, if_neg hl, hz]
  have h := hstep last
  rw [hlast, if_neg hl, (both _ _).mpr (hsame last.val last.isLt)] at h
  contradiction

theorem chain_location (hn : 3 ≤ n) (q : Fin n) :
    (chainTable hn).atPlace (chainColor q) q := by
  intro j
  change chainColor q j + chainColor q (next hn j) +
    (if j.val + 1 < n then 0 else 1) = if j = q then 1 else 0
  simp only [chainColor,next_val]
  split_ifs <;> first | decide | omega

theorem chain_count (hn : 3 ≤ n) (j : Fin n) :
    (chainTable hn).failures chainColor j = 1 := by
  unfold Table.failures
  have each (q : Fin n) : (chainTable hn).miss (chainColor q) j =
      if j = q then 1 else 0 := by
    rw [Table.miss,chain_location hn q]
    split_ifs <;> simp_all
  simp_rw [each]
  simp

/-- Every n ≥ 3 admits n joint possibilities attaining exactly one failure
per pair and one failed pair per possibility, for success share 1−1/n. -/
theorem attainment (hn : 3 ≤ n) :
    ∃ (T : Table (Fin n) (Fin n)) (x : Fin n → Fin n → Bit),
      T.inconsistent ∧ (∀ i, T.failures x i = 1) ∧
      (∀ q, T.atPlace (x q) q) :=
  ⟨chainTable hn,chainColor,chain_conflict hn,chain_count hn,chain_location hn⟩

end R2D201.Conflict

