import R2D.Bridge
/-!
# The first ten positions of the compressed eta product

With t = q^8, strip the initial q. All coefficients through t^9 are
independent of factors 1-t^k for k > 9. The functions below work with
coefficient lists in ascending order. We verify a polynomial identity
through degree nine and prove uniqueness from the coefficient recurrence.
No modularity assertion is used for these finite equalities.
-/
namespace R2D.Expansion

def factor (j : Nat) (l : List Int) : List Int :=
  List.zipWith (fun x y => x - y) l (List.replicate j 0 ++ l)

def product (steps : List Nat) : List Int :=
  steps.foldl (fun l k => factor k l) (1 :: List.replicate 9 0)

def numerator := product ([2,4,6,8] ++ [2,4,6,8] ++ [2,4,6,8] ++ [2,4,6,8])
def denominator := product ([1,2,3,4,5,6,7,8,9] ++ [4,8])
def candidate : List Int := [1,1,-2,-1,0,-2,1,0,0,2]

def terms (D : List Int) (C : Nat → Int) (k : Nat) : Int :=
  ((List.range k).map fun j => D.getD (j+1) 0 * C (k-1-j)).sum

def Solves (N D : List Int) (C : Nat → Int) (bound : Nat) : Prop :=
  D.getD 0 0 = 1 ∧ ∀ k, k < bound → C k + terms D C k = N.getD k 0

theorem forced (N D : List Int) (b : Nat) (C E : Nat → Int)
    (h : Solves N D C b) (g : Solves N D E b) (k : Nat) (hk : k < b) :
    C k = E k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have e : terms D C k = terms D E k := by
      unfold terms
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      have lt := List.mem_range.mp hj
      rw [ih (k-1-j) (by omega) (by omega)]
    have a := h.2 k hk
    have a' := g.2 k hk
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem eta_prefix :
    Solves numerator denominator (fun k => candidate.getD k 0) 10 := by
  have tests : (List.range 10).all (fun k => candidate.getD k 0 +
      terms denominator (fun j => candidate.getD j 0) k == numerator.getD k 0) = true := by
    decide
  exact ⟨by decide, fun k hk =>
    eq_of_beq ((List.all_eq_true.mp tests) k (List.mem_range.mpr hk))⟩

/-- q^17 and q^73 correspond to degrees 2 and 9 of the stripped series. -/
theorem two_prime_coefficients (C : Nat → Int) (h : Solves numerator denominator C 10) :
    C 2 = Quartic.rootCounts 17 ∧ C 9 = Quartic.rootCounts 73 := by
  rw [forced _ _ _ _ _ h eta_prefix 2 (by decide),
      forced _ _ _ _ _ h eta_prefix 9 (by decide),Quartic.counts17,Quartic.counts73]
  decide

/-- Trace and determinant agree at these primes, but the pair counts differ. -/
theorem two_reflection_primes :
    Quartic.roots 3 2 = [] ∧ Quartic.roots 3 4 = [] ∧
    Quartic.roots 7 2 = [3,4] ∧ Quartic.roots 7 4 = [2,5] ∧
    Quartic.rootCounts 3 = Quartic.rootCounts 7 ∧ Bridge.chi4 3 = Bridge.chi4 7 := by
  decide

end R2D.Expansion
