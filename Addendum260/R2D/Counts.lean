import R2D.Replacement

/-! Multiplicity counts representatives up to the boundary's replacements. -/
namespace R2D.Addendum260.Counts
open Replacement

variable {X : Type} {E : X → X → Prop}

def Representatives (E : X → X → Prop) (xs : List X) : Prop :=
  (∀ x, ∃ z ∈ xs, Same E z x) ∧ xs.Pairwise (fun x y => ¬ Same E x y)

def HasCount (E : X → X → Prop) (n : Nat) : Prop :=
  ∃ xs, Representatives E xs ∧ xs.length = n

theorem two_representatives (s : Split E) : Representatives E [s.a,s.b] := by
  constructor
  · intro x
    rcases s.covers x with h|h
    · exact ⟨s.a, by simp, h⟩
    · exact ⟨s.b, by simp, h⟩
  · simp [s.apart]

theorem three_impossible (s : Split E) {a b c : X}
    (ab : ¬ Same E a b) (ac : ¬ Same E a c) (bc : ¬ Same E b c) : False := by
  rw [← s.exact_code] at ab ac bc
  cases ha : s.code a <;> cases hb : s.code b <;> cases hc : s.code c <;>
    simp_all

theorem length_two (s : Split E) (xs : List X) (h : Representatives E xs) :
    xs.length = 2 := by
  obtain ⟨u,hu,au⟩ := h.1 s.a
  obtain ⟨v,hv,bv⟩ := h.1 s.b
  have uv : u ≠ v := by
    intro he
    subst v
    exact s.apart (au.symm.trans bv)
  match xs with
  | [] => simp at hu
  | [_] => simp only [List.mem_singleton] at hu hv
           exact (uv (hu.trans hv.symm)).elim
  | [_,_] => rfl
  | a::b::c::rest =>
    have p := List.pairwise_cons.mp h.2
    have q := List.pairwise_cons.mp p.2
    exact (three_impossible s (p.1 b (by simp)) (p.1 c (by simp)) (q.1 c (by simp))).elim

theorem count_iff_two (s : Split E) (n : Nat) : HasCount E n ↔ n = 2 := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact length_two s xs h
  · rintro rfl
    exact ⟨_,two_representatives s,rfl⟩

theorem split_of_two (h : HasCount E 2) : Nonempty (Split E) := by
  obtain ⟨xs,p,k⟩ := h
  match xs with
  | [a,b] =>
    refine ⟨⟨a,b,(List.pairwise_cons.mp p.2).1 b (by simp),?_⟩⟩
    intro x
    obtain ⟨y,hy,q⟩ := p.1 x
    simp at hy
    rcases hy with rfl|rfl
    · exact .inl q
    · exact .inr q
  | [] | [_] | _::_::_::_ => simp at k

theorem count_iff_binary :
    HasCount E 2 ↔ ∃ f : X → Bool, Onto f ∧ Exact E f := by
  rw [← binary_criterion]
  exact ⟨split_of_two,fun ⟨s⟩ => (count_iff_two s _).2 rfl⟩

/-- Any scale function, in particular ln, takes the same value at each local two. -/
theorem same_scale {Y : Type} (L : Nat → Y) (s : Split E) {n : Nat}
    (h : HasCount E n) : L n = L 2 := congrArg L ((count_iff_two s n).1 h)

theorem one_bit (s : Split E) {n : Nat} (h : HasCount E n) : Nat.log2 n = 1 := by
  rw [(count_iff_two s n).1 h]
  exact Nat.log2_two_pow (n := 1)

theorem exact_full_bits (d : Nat) : Nat.log2 (2 ^ d) = d := Nat.log2_two_pow

/-- At an arbitrary new resolution there can be many records over each old
realization. An onto projection suffices; no equal fiber-size assumption. -/
def pull {Y : Type} (p : Y → X) (E : X → X → Prop) (u v : Y) := Same E (p u) (p v)

theorem pull_closure {Y : Type} (p : Y → X) (u v : Y) :
    Same (pull p E) u v ↔ Same E (p u) (p v) := by
  constructor
  · have eqv : Equivalence (pull p E) :=
      ⟨fun _ => .refl _,fun h => Same.symm h,fun h g => Same.trans h g⟩
    exact least_equivalence eqv (fun _ _ h => h)
  · exact fun h => Same.edge (E := pull p E) h

theorem count_after_copies {Y : Type} (p : Y → X) (onto : Onto p) (s : Split E) :
    HasCount (pull p E) 2 := by
  apply count_iff_binary.mpr
  refine ⟨fun y => s.code (p y),?_,?_⟩
  · intro bit
    obtain ⟨x,hx⟩ := s.onto_code bit
    obtain ⟨z,hz⟩ := onto x
    exact ⟨z, (congrArg s.code hz).trans hx⟩
  · intro a b
    exact (s.exact_code (p a) (p b)).trans (pull_closure p a b).symm

end R2D.Addendum260.Counts
