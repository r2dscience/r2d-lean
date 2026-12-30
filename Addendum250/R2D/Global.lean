import Std

/-!
# Addendum 250. Finite quadratic twists and the global obstruction

All modular congruences below are ordinary natural remainders. No analytic
number theory or class field theory is built into the finite construction. It produces
an actual positive integer nonsquare at every odd prime in an arbitrary finite
sample. The global obstruction explicitly assumes the common splitting property
supplied by Chebotarev for finite-image representations. Interpreting our signs
as the local values of a quadratic field character is a classical input.
-/
namespace R2D.Global

/-! ## Local sign change and the degree-two polynomial -/

/-- A half-turn negates both coordinates of every column. -/
theorem negative_matrix (a b c d : Int) :
    (-a) + (-d) = -(a+d) ∧ (-a)*(-d) - (-b)*(-c) = a*d - b*c := by
  rw [Int.neg_mul_neg, Int.neg_mul_neg]
  exact ⟨by omega,rfl⟩

/-- Coefficients of the reciprocal of 1 − a T + δ T². -/
def coefficient (a δ : Int) : Nat → Int
  | 0 => 1
  | 1 => a
  | k+2 => a * coefficient a δ (k+1) - δ * coefficient a δ k

/-- The replacement acts on the whole sequence of prime powers.
    At even exponents the sign is unchanged. At odd exponents it is reversed. -/
theorem twist_even_odd (a δ : Int) (k : Nat) :
    coefficient (-a) δ (2*k) = coefficient a δ (2*k) ∧
    coefficient (-a) δ (2*k+1) = -coefficient a δ (2*k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have h : coefficient (-a) δ (2*k+2) = coefficient a δ (2*k+2) := by
      rw [coefficient, ih.2, ih.1, Int.neg_mul_neg]
      rfl
    rw [Nat.mul_succ]
    refine ⟨h,?_⟩
    change coefficient (-a) δ ((2*k+1)+2) = -coefficient a δ ((2*k+1)+2)
    conv => rhs; rw [coefficient]
    rw [coefficient, h, ih.2, Int.neg_mul, Int.mul_neg]
    rw [show 2*k+1+1=2*k+2 by omega]
    omega

/-! ## A finite counting argument -/

/-- An infinite sequence in a finite list repeats. -/
private theorem repeats {α : Type} (l : List α) (s : Nat → α) (h : ∀ i, s i ∈ l) :
    ∃ i j, i < j ∧ s i = s j := by
  classical
  induction l generalizing s with
  | nil => exact False.elim (List.not_mem_nil (h 0))
  | cons a l ih =>
    by_cases ha : ∃ i, s i = a
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ j, i < j ∧ s j = a
      · obtain ⟨j, hj, e⟩ := hb
        exact ⟨i, j, hj, hi.trans e.symm⟩
      · have ht : ∀ j, s (i+1+j) ∈ l := fun j =>
          (List.mem_cons.mp (h _)).resolve_left (fun e => hb ⟨i+1+j, by omega, e⟩)
        obtain ⟨j,k,hjk,e⟩ := ih (fun j => s (i+1+j)) ht
        exact ⟨i+1+j,i+1+k,by omega,e⟩
    · exact ih s (fun i =>
        (List.mem_cons.mp (h i)).resolve_left (fun e => ha ⟨i,e⟩))

private def orbit {p : Nat} (f : Fin p → Fin p) (x : Fin p) : Nat → Fin p
  | 0 => x
  | n+1 => f (orbit f x n)

private theorem orbit_hit {p : Nat} (f : Fin p → Fin p)
    (inj : ∀ {x y}, f x = f y → x = y)
    (x : Fin p) (i j : Nat) (h : i < j) (e : orbit f x i = orbit f x j) :
    ∃ y, f y = x := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨orbit f x j, e.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (inj e)

private theorem onto_of_inj {p : Nat} (f : Fin p → Fin p)
    (inj : ∀ {x y}, f x = f y → x = y) (x : Fin p) : ∃ y, f y = x := by
  obtain ⟨i, j, hij, e⟩ :=
    repeats (List.range p) (fun n => (orbit f x n).val)
      (fun _ => List.mem_range.mpr (Fin.isLt _))
  exact orbit_hit f inj x i j hij (Fin.ext e)

private theorem inj_of_onto {p : Nat} (f : Fin p → Fin p)
    (onto : ∀ y, ∃ x, f x = y) {x y : Fin p} (e : f x = f y) : x = y := by
  let g := fun t => Classical.choose (onto t)
  have fg : ∀ t, f (g t) = t := fun t => Classical.choose_spec (onto t)
  have ginj : ∀ {u v}, g u = g v → u = v := by
    intro a b k
    exact (fg a).symm.trans ((congrArg f k).trans (fg b))
  obtain ⟨a,rfl⟩ := onto_of_inj g ginj x
  obtain ⟨b,rfl⟩ := onto_of_inj g ginj y
  rw [fg,fg] at e
  exact congrArg g e

/-! ## Nonsquares and a finite family of congruences -/

def Nonsquare (p d : Nat) : Prop := ∀ x : Nat, (x*x)%p ≠ d%p

theorem avoids_zero {p d : Nat} (h : Nonsquare p d) : d%p ≠ 0 := by
  intro e
  exact h 0 (by simp [e])

/-- The collision of 1 and p−1 under squaring leaves some residue unseen. -/
theorem nonsquare_exists (p : Nat) (hp : 2 < p) :
    ∃ d, d < p ∧ Nonsquare p d := by
  have pos : 0 < p := by omega
  let f : Fin p → Fin p := fun i => ⟨(i.val*i.val)%p, Nat.mod_lt _ pos⟩
  have collision : f ⟨1,by omega⟩ = f ⟨p-1,by omega⟩ := by
    apply Fin.ext
    change (1*1)%p = ((p-1)*(p-1))%p
    have sq : (p-1)*(p-1) = p*(p-2)+1 := by
      obtain ⟨k,e⟩ : ∃ k, p = k+2 := ⟨p-2,by omega⟩
      rw [e, show k+2-1=k+1 by omega, Nat.add_sub_cancel]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    rw [sq, Nat.mul_add_mod, Nat.one_mul]
  apply Classical.byContradiction
  intro fail
  have onto : ∀ t, ∃ x, f x = t := by
    intro t
    have ex : ∃ x, (x*x)%p = t.val%p := by
      exact Classical.byContradiction fun h => fail ⟨t.val,t.isLt,fun x e => h ⟨x,e⟩⟩
    obtain ⟨x,h⟩ := ex
    refine ⟨⟨x%p,Nat.mod_lt _ pos⟩,Fin.ext ?_⟩
    change (x%p*(x%p))%p=t.val
    rw [← Nat.mul_mod,h,Nat.mod_eq_of_lt t.isLt]
  have k := congrArg Fin.val (inj_of_onto f onto collision)
  change (1:Nat)=p-1 at k
  omega

/-- A prime strictly larger than two, using only the divisor definition. -/
def OddPrime (p : Nat) : Prop := 2 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem pairwise_gcd {p q : Nat} (hp : OddPrime p) (hq : OddPrime q) (ne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with ok|u
  · exact ok
  rcases hq.2 _ (Nat.gcd_dvd_right p q) with ok|v
  · exact ok
  exact False.elim (ne (u.symm.trans v))

private theorem mod_dvd_sub {x y p : Nat} (e : x%p=y%p) : p ∣ x-y := by
  rw [← Nat.mod_add_div x p, ← Nat.mod_add_div y p,e,Nat.add_sub_add_left]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private theorem cancel_affine {p m a : Nat} (unit : Nat.gcd p m=1)
    {x y : Fin p} (e : (a+m*x.val)%p=(a+m*y.val)%p) : x.val ≤ y.val := by
  have h := mod_dvd_sub e
  rw [Nat.add_sub_add_left, ← Nat.mul_sub, ← Nat.dvd_gcd_mul_iff_dvd_mul, unit,Nat.one_mul] at h
  by_cases hxy : x.val ≤ y.val
  · exact hxy
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hxy)) h
  omega

theorem affine_hits {p m : Nat} (pos : 0 < p) (unit : Nat.gcd p m=1) (a d : Nat) :
    ∃ k, (a+m*k)%p=d%p := by
  let f : Fin p → Fin p := fun x => ⟨(a+m*x.val)%p,Nat.mod_lt _ pos⟩
  have inj : ∀ {x y}, f x = f y → x = y := by
    intro x y e
    exact Fin.ext (Nat.le_antisymm
      (cancel_affine (a:=a) unit (congrArg Fin.val e))
      (cancel_affine (a:=a) unit (congrArg Fin.val e.symm)))
  obtain ⟨k,e⟩ := onto_of_inj f inj ⟨d%p,Nat.mod_lt _ pos⟩
  exact ⟨k.val,congrArg Fin.val e⟩


def modulus : List Nat → Nat
  | [] => 1
  | p::ps => p * modulus ps

theorem divides_modulus {q : Nat} {ps : List Nat} (mem : q ∈ ps) : q ∣ modulus ps := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons p ps ih =>
    rw [modulus]
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

theorem new_prime_coprime {p : Nat} {ps : List Nat} (hp : OddPrime p)
    (good : ∀ q ∈ ps, OddPrime q) (fresh : p ∉ ps) : Nat.gcd p (modulus ps) = 1 := by
  induction ps with
  | nil => exact Nat.gcd_one_right _
  | cons q qs ih =>
    have hq := good q (by simp)
    have ne : p ≠ q := fun h => fresh (List.mem_cons.mpr (Or.inl h))
    rw [modulus, Nat.gcd_mul_right_right_of_gcd_eq_one (pairwise_gcd hp hq ne)]
    exact ih (fun r e => good r (List.mem_cons.mpr (Or.inr e)))
      (fun e => fresh (List.mem_cons.mpr (Or.inr e)))

/-- Adding a multiple of the product preserves all earlier residues. -/
theorem preserves_old {p : Nat} {ps : List Nat} (mem : p ∈ ps) (a k : Nat) :
    (a+modulus ps*k)%p = a%p := by
  obtain ⟨q,e⟩ := divides_modulus mem
  rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Simultaneously choose any prescribed residue at every sampled odd prime.
    Repetitions of a prime in the list are harmless. -/
theorem finite_crt (r : Nat → Nat) (ps : List Nat) (good : ∀ p ∈ ps, OddPrime p) :
    ∃ d, 0 < d ∧ ∀ p ∈ ps, d%p=r p%p := by
  induction ps with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons p ps ih =>
    have gp := good p (by simp)
    have gt : ∀ q ∈ ps, OddPrime q := fun q h => good q (List.mem_cons.mpr (Or.inr h))
    obtain ⟨a,pos,old⟩ := ih gt
    by_cases mem : p ∈ ps
    · refine ⟨a,pos,?_⟩
      intro q h
      rcases List.mem_cons.mp h with rfl|e
      · exact old _ mem
      · exact old _ e
    · obtain ⟨k,hk⟩ := affine_hits (Nat.lt_trans (by decide : 0 < 2) gp.1)
        (new_prime_coprime gp gt mem) a (r p)
      refine ⟨a+modulus ps*k,by omega,?_⟩
      intro q h
      rcases List.mem_cons.mp h with rfl|e
      · exact hk
      · rw [preserves_old e,old q e]

/-- Simultaneous negative quadratic signs at any finite family of odd primes. -/
theorem finite_nonsquares (ps : List Nat) (good : ∀ p ∈ ps, OddPrime p) :
    ∃ d, 0 < d ∧ ∀ p ∈ ps, Nonsquare p d := by
  classical
  let r : Nat → Nat :=
    fun p => if h : 2 < p then Classical.choose (nonsquare_exists p h) else 0
  obtain ⟨d,pos,h⟩ := finite_crt r ps good
  refine ⟨d,pos,?_⟩
  intro p mem x
  have hp := (good p mem).1
  rw [h p mem]
  dsimp only [r]
  rw [dif_pos hp]
  exact (Classical.choose_spec (nonsquare_exists p hp)).2 x

/-- At an odd prime this is the quadratic character of d at p. Only its
    unramified values are used in the simultaneous matching theorem. -/
noncomputable def quadraticSign (d p : Nat) : Int := by
  classical
  exact if d%p = 0 then 0 else if Nonsquare p d then -1 else 1

theorem nonsquare_sign {p d : Nat} (h : Nonsquare p d) : quadraticSign d p = -1 := by
  unfold quadraticSign
  rw [if_neg (avoids_zero h),if_pos h]

/-- A single positive parameter fits the reversed local traces and the
    original determinants, including all prime powers in the sample. -/
theorem finite_twist (ps : List Nat) (good : ∀ p ∈ ps, OddPrime p) (a δ : Nat → Int) :
    ∃ d, 0 < d ∧ ∀ p ∈ ps, quadraticSign d p = -1 ∧
      quadraticSign d p * a p = -a p ∧ (quadraticSign d p)^2 * δ p = δ p ∧
      ∀ k, coefficient (quadraticSign d p * a p) (δ p) (2*k) =
              coefficient (a p) (δ p) (2*k) ∧
            coefficient (quadraticSign d p * a p) (δ p) (2*k+1) =
              -coefficient (a p) (δ p) (2*k+1) := by
  obtain ⟨d,pos,h⟩ := finite_nonsquares ps good
  refine ⟨d,pos,?_⟩
  intro p mem
  rw [nonsquare_sign (h p mem),Int.neg_one_mul,show (-1:Int)^2=1 by decide,Int.one_mul]
  exact ⟨rfl,rfl,rfl,twist_even_odd _ _⟩

/-! ## Global obstruction

The theorem below applies to traces of two finite-image, two-dimensional
complex representations of the absolute Galois group of Q. Their common
splitting condition comes from Chebotarev applied to the compositum of the
two fixed fields. Here the condition is an explicit premise on two prime
tables, not an axiom of the project.
-/

/-- Arbitrarily large odd primes at which both traces equal the dimension. -/
def CommonSplit (a b : Nat → Int) : Prop :=
  ∀ bound : Nat, ∃ p, OddPrime p ∧ bound < p ∧ a p = 2 ∧ b p = 2

theorem split_disagrees {a b : Nat → Int} (split : CommonSplit a b) (bound : Nat) :
    ∃ p, OddPrime p ∧ bound < p ∧ b p ≠ -a p := by
  obtain ⟨p,hp,large,ha,hb⟩ := split bound
  exact ⟨p,hp,large,by rw [ha,hb]; decide⟩

/-- Hence the disagreement survives the omission of any finite initial segment. -/
theorem no_global_twist {a b : Nat → Int} (split : CommonSplit a b) :
    ¬ ∃ bound : Nat, ∀ p, OddPrime p → bound < p → b p = -a p := by
  rintro ⟨bound,agree⟩
  obtain ⟨p,hp,large,bad⟩ := split_disagrees split bound
  exact bad (agree p hp large)


/-- A class of candidates contains the quadratic twists of a fixed table a.
    Values at primes dividing d are left unspecified. For the quartic example
    a is unramified at all odd primes. -/
def IncludesTwists (C : (Nat → Int) → Prop) (a : Nat → Int) : Prop :=
  ∀ d : Nat, 0 < d → ∃ b, C b ∧
    ∀ p, OddPrime p → d%p ≠ 0 → b p = quadraticSign d p * a p

/-- Every finite sample has a candidate. Each single candidate fails at
    arbitrarily large primes. Neither the sample nor its witness is a bound
    on the larger comparison. -/
theorem finite_match_global_failure {C : (Nat → Int) → Prop} {a : Nat → Int}
    (twists : IncludesTwists C a) (splits : ∀ b, C b → CommonSplit a b) :
    (∀ ps : List Nat, (∀ p ∈ ps, OddPrime p) →
      ∃ b, C b ∧ ∀ p ∈ ps, b p = -a p) ∧
    (∀ b, C b → ∀ bound : Nat, ∃ p, OddPrime p ∧ bound < p ∧ b p ≠ -a p) := by
  refine ⟨?_,fun b h => split_disagrees (splits b h)⟩
  intro ps good
  obtain ⟨d,pos,ns⟩ := finite_nonsquares ps good
  obtain ⟨b,hb,localEq⟩ := twists d pos
  refine ⟨b,hb,?_⟩
  intro p mem
  rw [localEq p (good p mem) (avoids_zero (ns p mem)),nonsquare_sign (ns p mem),Int.neg_one_mul]

/-- A finite list of candidates satisfying common splitting can be excluded
    by at most one odd prime per candidate, even if all smaller primes are
    omitted. Together with finite_match_global_failure this proves that the
    family of witnesses cannot be confined to a fixed finite list. -/
theorem finite_list_excluded (a : Nat → Int) (bs : List (Nat → Int)) (bound : Nat)
    (split : ∀ b ∈ bs, CommonSplit a b) :
    ∃ ps : List Nat, ps.length = bs.length ∧
      (∀ p ∈ ps, OddPrime p ∧ bound < p) ∧
      ∀ b ∈ bs, ∃ p ∈ ps, b p ≠ -a p := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨p,hp,gt,e⟩ := split_disagrees (split b (by simp)) bound
    obtain ⟨ps,len,good,bad⟩ := ih (fun c hc => split c (List.mem_cons.mpr (Or.inr hc)))
    refine ⟨p::ps,by simp [len],?_,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨hp,gt⟩
      · exact good q h
    · intro c mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨p,by simp,e⟩
      · obtain ⟨q,hq,w⟩ := bad c h
        exact ⟨q,List.mem_cons.mpr (Or.inr hq),w⟩


/-- For a fixed finite family, agreement on each finite set of tests suffices
    for the existence of one witness on the entire domain. This direction
    does not use any arithmetic or splitting hypothesis. -/
theorem fixed_family_criterion {X Y : Type} (tests : X → Prop) (target : X → Y)
    (bs : List (X → Y)) :
    (∀ xs : List X, (∀ x ∈ xs, tests x) →
      ∃ b ∈ bs, ∀ x ∈ xs, b x = target x) ↔
    ∃ b ∈ bs, ∀ x, tests x → b x = target x := by
  classical
  constructor
  · intro localFit
    induction bs with
    | nil =>
      obtain ⟨b,h,_⟩ := localFit [] (by simp)
      exact False.elim (List.not_mem_nil h)
    | cons b bs ih =>
      by_cases full : ∀ x, tests x → b x = target x
      · exact ⟨b,by simp,full⟩
      · have bad : ∃ x, tests x ∧ b x ≠ target x := by
          apply Classical.byContradiction
          intro noBad
          exact full (fun x hx => Classical.byContradiction (fun ne => noBad ⟨x,hx,ne⟩))
        obtain ⟨x,hx,ne⟩ := bad
        have tail : ∀ xs : List X, (∀ y ∈ xs, tests y) →
            ∃ c ∈ bs, ∀ y ∈ xs, c y = target y := by
          intro xs hxs
          have all : ∀ y ∈ x::xs, tests y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl|h
            · exact hx
            · exact hxs y h
          obtain ⟨c,hc,e⟩ := localFit (x::xs) all
          rcases List.mem_cons.mp hc with rfl|k
          · exact False.elim (ne (e x (by simp)))
          · exact ⟨c,k,fun y h => e y (List.mem_cons.mpr (Or.inr h))⟩
        obtain ⟨c,hc,ok⟩ := ih tail
        exact ⟨c,List.mem_cons.mpr (Or.inr hc),ok⟩
  · rintro ⟨b,hb,all⟩ xs h
    exact ⟨b,hb,fun x hx => all x (h x hx)⟩

end R2D.Global
