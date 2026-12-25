import Std

namespace R2D211

/-!
In each context, r tests the effect of a record on a binary prospect.
s tests the effect of that very prospect on a continuation at the reference
record. Both comparisons must be admitted. If the correspondence is lost,
the table below allows every matching of the two lists on that population.
-/
namespace Links

abbrev Prospect := Bool → Bool
abbrev Act := Bool → Bool → Bool
def first (p : Prospect) : Prop := p false ≠ p true
def second (a : Act) : Prop := a false false ≠ a false true
def route (p : Prospect) (a : Act) : Prop :=
  a false (p false) ≠ a false (p true)

/-- Evaluating the changed prospect at the same reference history fixes
the direct input from history. The binary assumption is important. -/
theorem two_links (p : Prospect) (a : Act) :
    route p a ↔ first p ∧ second a := by
  unfold route first second
  cases h : p false <;> cases k : p true <;> simp [ne_comm]

/-- Equation (211.6) permits either choice of reference record. -/
theorem reference_iff (p : Prospect) (a : Act) (t : Bool) :
    a t (p false) ≠ a t (p true) ↔ p false ≠ p true ∧ a t false ≠ a t true := by
  cases t with
  | false => exact two_links p a
  | true => exact two_links p (fun _ b => a true b)

/-- Effects on this route can cancel in the natural comparison. -/
theorem cancellation :
    ∃ p : Prospect, ∃ a : Act, route p a ∧
      a false (p false) = a true (p true) :=
  ⟨id, fun h b => h ^^ b, by unfold route; decide⟩

/-- A total difference alone may ignore that particular prospect. -/
theorem direct_only :
    ∃ p : Prospect, ∃ a : Act, first p ∧ ¬ route p a ∧
      a false (p false) ≠ a true (p true) :=
  ⟨id, fun h _ => h, by unfold first route; decide⟩

/-- The counts refer to neither, only the first, only the second, and both. -/
def Fits (n r s j : Nat) : Prop :=
  ∃ u v w : Nat, u + v + w + j = n ∧ v + j = r ∧ w + j = s

theorem sharp (n r s j : Nat) :
    Fits n r s j ↔ r+s ≤ n+j ∧ j ≤ r ∧ j ≤ s := by
  constructor
  · rintro ⟨u,v,w,h,hv,hw⟩
    omega
  · rintro ⟨h,hv,hw⟩
    exact ⟨n+j-(r+s),r-j,s-j,by omega⟩

theorem ends (n r s : Nat) (hr : r ≤ n) (hs : s ≤ n) :
    Fits n r s (r+s-n) ∧ Fits n r s (min r s) := by
  rw [sharp, sharp]
  omega

theorem forces_route (n r s : Nat) (hr : r ≤ n) (hs : s ≤ n) :
    (∀ j, Fits n r s j → 0 < j) ↔ n < r+s := by
  constructor
  · intro h
    have t := h _ (ends n r s hr hs).1
    omega
  · intro h j f
    rw [sharp] at f
    omega

theorem ambiguous (n r s : Nat) :
    (Fits n r s 0 ∧ ∃ j, Fits n r s j ∧ 0 < j) ↔
    0 < r ∧ 0 < s ∧ r+s ≤ n := by
  rw [sharp]
  constructor
  · rintro ⟨h,j,hj,hpos⟩
    rw [sharp] at hj
    omega
  · intro h
    refine ⟨by omega,1,?_,by omega⟩
    rw [sharp]
    omega

theorem exactly_two (j : Nat) : Fits 4 2 2 j ↔ j ≤ 2 := by
  rw [sharp]
  omega
theorem three_and_two (j : Nat) : Fits 4 3 2 j ↔ j=1 ∨ j=2 := by
  rw [sharp]
  omega
end Links

end R2D211
