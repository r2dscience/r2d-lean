import R2D.Reference
import R2D.Enclosure

/-! Exact uniform counts, bit units and grouping. The information of a
uniform fiber of size w in a domain of size N is encoded by the identity
N = w * 2^b. All information comparisons here have exact integer bits. -/
namespace R2D.Addendum259.Counts
open Reference

theorem enumeration : states.Nodup ∧ ∀ x, x ∈ states := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u,v⟩
  cases u <;> cases v <;> decide

def fiber (q : Reading) (a : Bool) := states.filter (fun s => q s == a)

def joint (q r : Reading) (a b : Bool) :=
  (fiber q a).filter (fun s => r s == b)

theorem pairs :
    fiber row false = [A,B] ∧ fiber row true = [C,D] ∧
    fiber col false = [A,C] ∧ fiber col true = [B,D] ∧
    fiber diag false = [A,D] ∧ fiber diag true = [B,C] := by decide

theorem cells (a b : Bool) : joint row col a b = [(a,b)] := by
  cases a <;> cases b <;> decide

theorem two (q : Reading) (h : Admissible q) (a : Bool) :
    (fiber q a).length = 2 := by
  rcases h with rfl | rfl | rfl <;> cases a <;> decide

theorem independent (a b : Bool) :
    (joint row col a b).length * states.length =
    (fiber row a).length * (fiber col b).length := by
  cases a <;> cases b <;> decide

def Bits (total w b : Nat) := 0 < w ∧ total = w * 2^b

theorem unique_bits {n w i j : Nat} (a : Bits n w i) (b : Bits n w j) : i = j := by
  have h := Nat.eq_of_mul_eq_mul_left a.1 (a.2.symm.trans b.2)
  exact Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h.symm))

theorem compose {n w v i j : Nat} (a : Bits n w i) (b : Bits w v j) :
    Bits n v (i+j) := by
  refine ⟨b.1, ?_⟩
  rw [a.2,b.2,Nat.add_comm i j,Nat.pow_add,Nat.mul_assoc]

theorem single_bit (q : Reading) (h : Admissible q) (a : Bool) :
    Bits states.length (fiber q a).length 1 ∧ Bits (fiber q a).length 1 1 := by
  rw [two q h]
  exact ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩⟩

theorem joint_bits (a b : Bool) :
    Bits (fiber row a).length (joint row col a b).length 1 ∧
    Bits states.length (joint row col a b).length 2 := by
  have h : Bits (fiber row a).length (joint row col a b).length 1 := by
    rw [cells, two row (.inl rfl)]
    exact ⟨Nat.zero_lt_succ _,rfl⟩
  exact ⟨h,compose (single_bit row (.inl rfl) a).1 h⟩

/-- A binary fiber carries exactly one unit of log₂ multiplicity.
The Boltzmann weight can be evaluated in arbitrary chosen log units. -/
theorem entropy {Y : Type} [Mul Y] (k : Y) (log : Nat → Y)
    (q : Reading) (h : Admissible q) (a : Bool) :
    k * log (fiber q a).length = k * log 2 := by rw [two q h]

/-- Up to exchanging the class names, every balanced binary reading of
four positions is one of the three pairings. The normalization assigns
A to false. -/
def normalized (q : Reading) (s : State) := xor (q A) (q s)

theorem norm_equiv (q : Reading) (s t : State) :
    normalized q s = normalized q t ↔ q s = q t := by
  unfold normalized
  cases q A <;> cases q s <;> cases q t <;> decide

def byValues (a b c d : Bool) (s : State) :=
  if row s then (if col s then d else c) else (if col s then b else a)

theorem from_values (q : Reading) : q = byValues (q A) (q B) (q C) (q D) := by
  funext s
  obtain ⟨u,v⟩ := s
  cases u <;> cases v <;> rfl

def code (q : Reading) := (q A,q B,q C,q D)

theorem code_equal {q r : Reading} (e : code q = code r) : q = r := by
  apply funext
  apply (all_states (fun x => q x = r x)).mpr
  simpa only [code,Prod.mk.injEq] using e

theorem classify (q : Reading) (bal : (fiber q false).length = 2) :
    Admissible (normalized q) := by
  have tests : ∀ a b c d : Bool, (fiber (byValues a b c d) false).length = 2 →
      (code (normalized (byValues a b c d)) = code row ∨
       code (normalized (byValues a b c d)) = code col ∨
       code (normalized (byValues a b c d)) = code diag) := by decide
  rw [from_values q] at bal ⊢
  rcases tests _ _ _ _ bal with h|h|h
  · exact .inl (code_equal h)
  · exact .inr (.inl (code_equal h))
  · exact .inr (.inr (code_equal h))

end R2D.Addendum259.Counts
