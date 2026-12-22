import R2DProofs.CompatibleLimits
import R2DProofs.RepeatedMark

/-!
# Realizing every compatible chain alone is insufficient

This mathematical comparison domain admits all binary answer patterns.
It provides the converse independence check to the finite cycles.
It is not an assumption of infinitely realized physical records.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.AllPatterns
open CountedContext RepeatedMark CompatibleLimits

abbrev Pattern := ℕ → Bool
def seen (u : Pattern) := u 0
def shift (u : Pattern) (i : ℕ) := u (i+1)
abbrev read := view seen
abbrev E := count shift

theorem at_index (n : ℕ) (u : Pattern) : seen (walk shift n u) = u n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact ih (shift u)

theorem agree (n : ℕ) (x y : Cut Pattern) :
    same read E n x y ↔ ∀ i ≤ n, x.1 i = y.1 i := by
  rw [window]
  simp only [Agree,at_index]

theorem finite (n : ℕ) :
    Finite (RefinementLimit.Level read E n) := finite_level seen shift n

theorem complete : Realizes read E := by
  intro w h
  refine ⟨(fun i => (w i).1 i,false),fun n => (agree _ _ _).mpr ?_⟩
  intro j hj
  exact ((agree _ _ _).mp (chain_agreement _ _ h hj) j le_rfl).symm

theorem open_at (x : Cut Pattern) (n : ℕ) : ¬ Resolved read E n x := by
  let y : Cut Pattern := ((fun i => if i = n+1 then !(x.1 i) else x.1 i),false)
  have h : same read E n x y := by
    apply (agree _ _ _).mpr
    intro j hj
    simp [y,show j ≠ n+1 by omega]
  intro t
  have a := (agree _ _ _).mp (t y h (n+1)) (n+1) le_rfl
  simp [y] at a

theorem fails : ¬ Individual read E := by
  intro h
  obtain ⟨n,k⟩ := h (fun _ => false,false)
  exact open_at _ n k

theorem unending : ¬ Exhaustion.Exhausts (answer read E) := by
  rw [exhaustion_iff,criterion read E finite]
  exact fun t => fails t.1

end R2D.Proofs.AllPatterns
