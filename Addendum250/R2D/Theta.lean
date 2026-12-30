import R2D.Quartic

/-!
# The arithmetic step from sums of two squares to root counts

We expose the classical number-theoretic inputs as fields of Inputs p.
In particular, the field called quartic_criterion is the classical
biquadratic residue criterion. Neither modularity nor a formula for the
difference of the two counts is part of Inputs p.
-/
namespace R2D.Theta
open R2D.Quartic

def Legs (p u w : Nat) : Prop := u%2 = 1 ∧ 0 < w ∧ w%2 = 0 ∧ p = u*u + w*w
def N (p d : Nat) := (roots p d).length

structure Inputs (p : Nat) : Prop where
  odd : p%2 = 1
  existence : p%4 = 1 → ∃ u w, Legs p u w
  uniqueness : ∀ u w a b, Legs p u w → Legs p a b → w = b
  square_two : N p 2 = if p%8 = 1 ∨ p%8 = 7 then 2 else 0
  cyclic : p%4 = 3 → N p 4 = N p 2
  four_or_zero : p%4 = 1 → N p 4 = 0 ∨ N p 4 = 4
  quartic_criterion : p%4 = 1 → (0 < N p 4 ↔ ∃ u b, Legs p u (8*b))

def Describes (p : Nat) (vs : List Nat) : Prop :=
  vs.Nodup ∧ (∀ b, b ∈ vs ↔ ∃ u, Legs p u (4*b))

/-- The positive b list counts both signs in the theta series.
    The b=0 term cannot occur for prime p. -/
def signedSum (vs : List Nat) : Int :=
  (vs.map (fun b => if b%2 = 0 then (2:Int) else -2)).sum

theorem residue (p u w : Nat) (h : Legs p u w) : p%8 = 1 ↔ w%4 = 0 := by
  have small : ∀ a b : Fin 8, a.val%2 = 1 →
      (((a.val*a.val)%8 + (b.val*b.val)%8)%8 = 1 ↔ b.val%4 = 0) := by decide
  rw [h.2.2.2,Nat.add_mod,Nat.mul_mod,Nat.mul_mod w w]
  have r := small ⟨u%8,by omega⟩ ⟨w%8,by omega⟩
  simp only [Fin.val_mk, Nat.mod_mod_of_dvd u (by decide : 2∣8),
    Nat.mod_mod_of_dvd w (by decide : 4∣8)] at r
  exact r h.1

theorem normalized {p : Nat} (k : Inputs p) (ok : p%8=1) :
    ∃ u b, Legs p u (4*b) := by
  obtain ⟨u,w,h⟩ := k.existence (by omega)
  have d := (residue _ _ _ h).mp ok
  exact ⟨u,w/4,by rwa [show 4*(w/4) = w by omega]⟩

theorem only_entry {p u b : Nat} (k : Inputs p) (h : Legs p u (4*b))
    {vs} (hv : Describes p vs) : vs = [b] := by
  have eq (t : Nat) (mem : t ∈ vs) : t = b := by
    obtain ⟨a,l⟩ := (hv.2 t).mp mem
    have w := k.uniqueness _ _ _ _ l h
    omega
  have haveB := (hv.2 b).mpr ⟨u,h⟩
  cases vs with
  | nil => simp at haveB
  | cons x xs =>
    have xb := eq x List.mem_cons_self
    have no := (List.nodup_cons.mp hv.1).1
    have nil : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have ey : y = x := (eq y (List.mem_cons_of_mem _ hy)).trans xb.symm
      exact no (ey ▸ hy)
    rw [nil,xb]

theorem even_index {p u b : Nat} (k : Inputs p) (ok : p%4 = 1)
    (h : Legs p u (4*b)) : 0 < N p 4 ↔ b%2 = 0 := by
  rw [k.quartic_criterion ok]
  constructor
  · rintro ⟨a,v,g⟩
    have e := k.uniqueness _ _ _ _ h g
    omega
  · intro he
    exact ⟨u,b/2,by rwa [show 8*(b/2) = 4*b by omega]⟩

theorem off_support {p : Nat} (k : Inputs p) (bad : p%8 ≠ 1) :
    N p 4 = N p 2 := by
  have odd := k.odd
  rcases (show p%4=1 ∨ p%4=3 by omega) with one|three
  · have no : ¬ 0 < N p 4 := by
      rw [k.quartic_criterion one]
      rintro ⟨u,b,h⟩
      exact bad ((residue _ _ _ h).mpr (by omega))
    rw [k.square_two,if_neg (by omega)]
    omega
  · exact k.cyclic three

/-- All odd primes, conditional on the listed classical inputs. -/
theorem count_equals_sum {p : Nat} (k : Inputs p) {vs} (hv : Describes p vs) :
    rootCounts p = signedSum vs := by
  change (N p 4 : Int) - (N p 2 : Int) = _
  by_cases ok : p%8 = 1
  · obtain ⟨u,b,h⟩ := normalized k ok
    have e := even_index k (by omega) h
    have f := k.four_or_zero (by omega)
    rw [only_entry k h hv,k.square_two,if_pos (.inl ok)]
    simp only [signedSum,List.map_singleton,List.sum_cons,List.sum_nil]
    split <;> omega
  · have empty : vs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨u,h⟩ := (hv.2 b).mp hb
      exact ok ((residue _ _ _ h).mpr (by omega))
    rw [empty,off_support k ok,Int.sub_self]
    rfl

end R2D.Theta
