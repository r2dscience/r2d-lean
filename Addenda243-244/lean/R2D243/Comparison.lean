/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import R2D243.Cycles
import R2D243.FirstCounts
import R2D243.Spectrum

/-!
# Addendum 243. Connecting the cycle count to the level count

All indices of an observed table are shifted by one. There is no row or
column at zero. In particular the unobserved coefficient cannot enter as a
label of a passage, even when the entire positive table is available.
-/

namespace R2D243.Comparison
open Cycles
variable {W : Nat → Nat} {words cycles : Catalogue W}

/-- Count the cycle representatives in each positive bidegree. -/
def observed (c : Catalogue W) : Spectrum.Table :=
  fun i j => (c (i+1) (j+1)).length

theorem catalogue_table (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) (s : Nat) :
    observed cycles = Spectrum.table (Spectrum.series W s) := by
  funext i j
  rw [Spectrum.table_entry]
  exact positive_counts h b (Nat.succ_pos _) (Nat.succ_pos _)

theorem recover_positive (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) (n : Nat) :
    observed cycles 0 n = W (n+1) := by
  rw [catalogue_table h b 0, Spectrum.first_row]

/-- The conclusion still holds when the observed counts are supplied
by a word catalogue and the two weight-two splits have to balance. -/
theorem same_observation_different_primaries (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) (low : FirstCounts.Matches W) :
    observed cycles = Spectrum.table (Spectrum.series W 0) ∧
    observed cycles = Spectrum.table (Spectrum.series W 24) ∧
    Spectrum.series W 0 ≠ Spectrum.series W 24 ∧
    W 1 = 1 + 0 + 196883 ∧ W 1 = 1 + 24 + 196859 ∧
    196859 ≠ (196883 : Nat) := by
  refine ⟨catalogue_table h b 0, catalogue_table h b 24, ?_,
    (FirstCounts.first_four low).1, (FirstCounts.first_four low).1, by decide⟩
  exact fun e => (by decide : 0 ≠ 24) ((Spectrum.full_series_eq_iff W 0 24).mp e)

/-- Equal products fix the total, without an identification of labels. -/
theorem factor_transfer_counts (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) {i j k l : Nat}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (same : i*j = k*l) :
    (cycles i j).length = (cycles k l).length := by
  rw [positive_counts h b hi hj, positive_counts h b hk hl, same]

theorem first_transfer (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) (low : FirstCounts.Matches W) :
    (cycles 1 4).length = 20245856256 ∧
    (cycles 2 2).length = W 3 + (FirstCounts.pairs (W 1)).length := by
  have at14 : (cycles 1 4).length = W 4 :=
    positive_counts h b (by decide) (by decide)
  have at22 : (cycles 2 2).length = W 4 :=
    positive_counts h b (by decide) (by decide)
  exact ⟨at14.trans (FirstCounts.first_four low).2.2.2,
    at22.trans (FirstCounts.two_passage_count low).2.symm⟩

theorem length_le_x (w : Word W) : w.length ≤ xDegree w := by
  induction w with
  | nil => simp
  | cons p t ih =>
    change t.length + 1 ≤ p.i + 1 + xDegree t
    omega

theorem length_at_one {w : Word W} (h : xDegree w = 1) : w.length = 1 := by
  have := length_le_x w
  cases w with
  | nil => simp [xDegree] at h
  | cons p t => simp only [List.length_cons] at *; omega

theorem primitive_two_iff (p q : Passage W) :
    Primitive [p,q] ↔ p ≠ q := by
  simp [Primitive, starts, List.nodup_cons]
  exact ⟨fun h e => h e e.symm, fun h e => False.elim (h e)⟩

theorem two_passage_witness (low : FirstCounts.Matches W) :
    ∃ w : Word W, xDegree w = 2 ∧ yDegree w = 2 ∧ Primitive w ∧ w.length = 2 := by
  have hw : W (0+0+1) = 196884 := (FirstCounts.first_four low).1
  let p : Passage W := ⟨0,0,⟨0, by omega⟩⟩
  let q : Passage W := ⟨0,0,⟨1, by omega⟩⟩
  refine ⟨[p,q], rfl, rfl, (primitive_two_iff p q).mpr ?_, rfl⟩
  intro e
  have bad : 0 = 1 := congrArg (fun x : Passage W => x.label.val) e
  contradiction

/-- The length obstruction already holds for the actual labeled words,
without assuming the denominator identity. -/
theorem length_obstruction (low : FirstCounts.Matches W) :
    ¬ ∃ f : Word W → Word W, ∀ w, xDegree w = 2 → yDegree w = 2 → Primitive w →
      xDegree (f w) = 1 ∧ yDegree (f w) = 4 ∧ (f w).length = w.length := by
  rintro ⟨f,h⟩
  obtain ⟨w,x,y,p,two⟩ := two_passage_witness low
  obtain ⟨one,_,eq⟩ := h w x y p
  have bad : 1 = 2 := (length_at_one one).symm.trans (eq.trans two)
  contradiction

end R2D243.Comparison
