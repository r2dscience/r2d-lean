import Std

/-!
# 265. The Ising Hamiltonian from Enclosing Multiplicity

Everything below uses natural counts, with quotients compared by cross
multiplication. No logarithm, Gibbs distribution or energy is assumed.
A list with no duplicate encodes a finite set of marked sites. The count
is invariant under permutations of that list.
-/

namespace R2D.A265

/-- Unreduced positive rational number. -/
structure Ratio where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace Ratio

def one : Ratio := ⟨1, 1, by decide, by decide⟩

def mul (x y : Ratio) : Ratio :=
  ⟨x.num * y.num, x.den * y.den,
   Nat.mul_pos x.num_pos y.num_pos, Nat.mul_pos x.den_pos y.den_pos⟩

def power (x : Ratio) (n : Nat) : Ratio :=
  ⟨x.num ^ n, x.den ^ n, Nat.pow_pos x.num_pos, Nat.pow_pos x.den_pos⟩

/-- Equality of values, regardless of reduction. -/
def Same (x y : Ratio) : Prop := x.num * y.den = y.num * x.den

theorem Same.refl (x : Ratio) : Same x x := rfl

theorem Same.symm {x y : Ratio} (h : Same x y) : Same y x := Eq.symm h

theorem Same.trans {x y z : Ratio} (h : Same x y) (k : Same y z) : Same x z := by
  unfold Same at *
  apply Nat.mul_left_cancel y.den_pos
  calc
    _ = x.num * y.den * z.den := by ac_rfl
    _ = y.num * x.den * z.den := by rw [h]
    _ = y.num * z.den * x.den := by ac_rfl
    _ = z.num * y.den * x.den := by rw [k]
    _ = _ := by ac_rfl

theorem Same.mul {a b c d : Ratio} (h : Same a b) (k : Same c d) :
    Same (a.mul c) (b.mul d) := by
  unfold Same at *
  change a.num * c.num * (b.den * d.den) = b.num * d.num * (a.den * c.den)
  calc
    _ = a.num * b.den * (c.num * d.den) := by ac_rfl
    _ = b.num * a.den * (d.num * c.den) := by rw [h,k]
    _ = _ := by ac_rfl

theorem unit_left (a : Ratio) : Same (one.mul a) a := by
  simp [Same, mul, one]

theorem unit_right (a : Ratio) : Same (a.mul one) a := by
  simp [Same, mul, one]

end Ratio

open Ratio

variable {V : Type}

/-- Conditions on the geometry, independent of the count. -/
structure Geometry (V : Type) where
  edge : V → V → Bool
  symm : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false
  noTriangle : ∀ i j k, edge i j = true → edge i k = true → edge j k = false

/-- The values on lists with repeated sites are unused. -/
structure Count (V : Type) where
  W : List V → Nat
  positive : ∀ s, 0 < W s
  perm : ∀ {s t}, s.Perm t → W s = W t

namespace Count

variable (c : Count V)

/-- Relative weight for adding site i to a background s. -/
def gain (i : V) (s : List V) : Ratio :=
  ⟨c.W (i :: s), c.W s, c.positive _, c.positive _⟩

def relative (s : List V) : Ratio :=
  ⟨c.W s, c.W [], c.positive _, c.positive _⟩

/-- Multiplicative mixed difference, using the two orders of adding i,j. -/
def cross (i j : V) (s : List V) : Ratio :=
  ⟨c.W (i :: j :: s) * c.W s, c.W (i :: s) * c.W (j :: s),
   Nat.mul_pos (c.positive _) (c.positive _), Nat.mul_pos (c.positive _) (c.positive _)⟩

/-- Locality means that a change at a nonneighbor leaves the relative
opening count unchanged. No assumption is made on edges. -/
def Local (G : Geometry V) : Prop := ∀ (i j : V) (s : List V),
  i ≠ j → i ∉ s → j ∉ s → s.Nodup → G.edge i j = false →
  Same (c.gain i (j :: s)) (c.gain i s)

theorem cross_symm (i j : V) (s : List V) :
    Same (c.cross i j s) (c.cross j i s) := by
  simp only [Same, cross, c.perm (List.Perm.swap j i s)]
  ac_rfl

theorem cross_nonedge {G : Geometry V} (loc : c.Local G)
    (i j : V) (s : List V) (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s)
    (hs : s.Nodup) (hn : G.edge i j = false) :
    Same (c.cross i j s) one := by
  simpa [Same, cross, gain, one] using loc i j s hij hi hj hs hn

/-- If k is a nonneighbor of i, remove k in both comparisons at i. -/
theorem cross_drop {G : Geometry V} (loc : c.Local G)
    (i j k : V) (s : List V) (hij : i ≠ j)
    (hi : i ∉ k :: s) (hj : j ∉ k :: s) (hs : (k :: s).Nodup)
    (hn : G.edge i k = false) :
    Same (c.cross i j (k :: s)) (c.cross i j s) := by
  have ⟨hik, hi'⟩ := not_or.mp (mt List.mem_cons.mpr hi)
  have ⟨hjk, hj'⟩ := not_or.mp (mt List.mem_cons.mpr hj)
  have ⟨hk, hs'⟩ := List.nodup_cons.mp hs
  have h1 := loc i k s hik hi' hk hs' hn
  have h2 := loc i k (j :: s) hik (by simp [hij, hi']) (by simp [Ne.symm hjk, hk])
    (List.nodup_cons.mpr ⟨hj', hs'⟩) hn
  simp only [Same, gain] at h1 h2
  rw [c.perm ((List.Perm.swap j k s).cons i), c.perm (List.Perm.swap j k s)] at h2
  simp only [Same, cross]
  calc
    _ = c.W (i::j::k::s) * c.W (j::s) * (c.W (i::s) * c.W (k::s)) := by ac_rfl
    _ = c.W (i::j::s) * c.W (j::k::s) * (c.W (i::k::s) * c.W s) := by rw [h2, ← h1]
    _ = _ := by ac_rfl

/-- The triangle-free hypothesis forces a constant cross-ratio on each edge. -/
theorem edge_constant {G : Geometry V} (loc : c.Local G)
    (i j : V) (s : List V) (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) (hs : s.Nodup)
    (he : G.edge i j = true) : Same (c.cross i j s) (c.cross i j []) := by
  induction s with
  | nil => exact Same.refl _
  | cons k s ih =>
    have hi' : i ∉ s := fun h => hi (List.mem_cons_of_mem _ h)
    have hj' : j ∉ s := fun h => hj (List.mem_cons_of_mem _ h)
    refine Same.trans ?_ (ih hi' hj' (List.nodup_cons.mp hs).2)
    cases h : G.edge i k with
    | false => exact c.cross_drop loc i j k s hij hi hj hs h
    | true =>
      have hz := G.noTriangle i j k he h
      exact (c.cross_symm i j (k::s)).trans
        ((c.cross_drop loc j i k s (Ne.symm hij) hj hi hs hz).trans (c.cross_symm j i s))

/-- The unique one-site factor is the ratio at empty background. -/
def site (i : V) := c.gain i []

/-- Missing edges contribute the multiplicative unit. -/
def bond (G : Geometry V) (i j : V) :=
  if G.edge i j then c.cross i j [] else one

theorem all_cross {G : Geometry V} (loc : c.Local G)
    (i j : V) (s : List V) (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) (hs : s.Nodup) :
    Same (c.cross i j s) (c.bond G i j) := by
  cases h : G.edge i j with
  | false =>
    simpa only [bond, h, Bool.false_eq_true, if_false] using
      c.cross_nonedge loc i j s hij hi hj hs h
  | true =>
    simpa only [bond, h, if_true] using c.edge_constant loc i j s hij hi hj hs h

/-- Product of bond factors between i and the marked sites of s. -/
def links (G : Geometry V) (i : V) : List V → Ratio
  | [] => one
  | j :: s => (c.bond G i j).mul (links G i s)

def sites : List V → Ratio
  | [] => one
  | i :: s => (c.site i).mul (sites s)

/-- Each unordered pair appears once, at its earlier endpoint in the list. -/
def bonds (G : Geometry V) : List V → Ratio
  | [] => one
  | i :: s => (c.links G i s).mul (bonds G s)

/-- The relative gain for a mark over an arbitrary background. -/
theorem gain_formula {G : Geometry V} (loc : c.Local G)
    (i : V) (s : List V) (hi : i ∉ s) (hs : s.Nodup) :
    Same (c.gain i s) ((c.site i).mul (c.links G i s)) := by
  induction s with
  | nil => exact (unit_right _).symm
  | cons j s ih =>
    have ⟨hij, hi'⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    have ⟨hj, hs'⟩ := List.nodup_cons.mp hs
    have step : Same (c.gain i (j :: s)) ((c.cross i j s).mul (c.gain i s)) := by
      simp only [Same, cross, gain, mul]
      ac_rfl
    refine step.trans (((c.all_cross loc i j s hij hi' hj hs').mul (ih hi' hs')).trans ?_)
    simp only [Same, links, mul]
    ac_rfl

/-- General recognition theorem for a positive count on a triangle-free
graph. The factors are computed solely from empty, singleton and pair counts. -/
theorem factorization {G : Geometry V} (loc : c.Local G)
    (s : List V) (hs : s.Nodup) :
    Same (c.relative s) ((c.sites s).mul (c.bonds G s)) := by
  induction s with
  | nil => simp [Same, relative, sites, bonds, one, mul]
  | cons i s ih =>
    have ⟨hi,hs'⟩ := List.nodup_cons.mp hs
    have step : Same (c.relative (i::s)) ((c.gain i s).mul (c.relative s)) := by
      simp only [Same, relative, gain, mul]
      ac_rfl
    refine step.trans (((c.gain_formula loc i s hi hs').mul (ih hs')).trans ?_)
    simp only [Same, sites, bonds, mul]
    ac_rfl

/-- For a specified site i, the number of its neighbors in s. -/
def degreeIn (G : Geometry V) (i : V) : List V → Nat
  | [] => 0
  | j :: s => if G.edge i j then degreeIn G i s + 1 else degreeIn G i s

/-- Internal marked edges. No factors of two occur in this definition. -/
def edgeCount (G : Geometry V) : List V → Nat
  | [] => 0
  | i :: s => degreeIn G i s + edgeCount G s

theorem uniform_sites {a : Ratio} (ha : ∀ i, Same (c.site i) a)
    (s : List V) : Same (c.sites s) (a.power s.length) := by
  induction s with
  | nil => simp [Same, sites, power, one]
  | cons i s ih =>
    refine ((ha i).mul ih).trans ?_
    simp only [Same, mul, power, List.length_cons, Nat.pow_succ']

theorem uniform_links {G : Geometry V} {b : Ratio}
    (hb : ∀ i j, G.edge i j = true → Same (c.cross i j []) b)
    (i : V) (s : List V) : Same (c.links G i s) (b.power (degreeIn G i s)) := by
  induction s with
  | nil => simp [Same, links, power, one, degreeIn]
  | cons j s ih =>
    cases h : G.edge i j with
    | false =>
      simp only [links, bond, degreeIn, h, Bool.false_eq_true, if_false]
      exact (unit_left _).trans ih
    | true =>
      simp only [links, bond, degreeIn, h, if_true]
      refine ((hb i j h).mul ih).trans ?_
      simp only [Same, mul, power, Nat.pow_succ']

theorem uniform_bonds {G : Geometry V} {b : Ratio}
    (hb : ∀ i j, G.edge i j = true → Same (c.cross i j []) b)
    (s : List V) : Same (c.bonds G s) (b.power (edgeCount G s)) := by
  induction s with
  | nil => simp [Same, bonds, power, one, edgeCount]
  | cons i s ih =>
    refine ((c.uniform_links hb i s).mul ih).trans ?_
    simp only [Same, mul, power, edgeCount, Nat.pow_add]

/-- The two-parameter weight W(s)/W(empty) = a^|s| b^E(s). -/
theorem uniform_factorization {G : Geometry V} (loc : c.Local G) (a b : Ratio)
    (ha : ∀ i, Same (c.site i) a)
    (hb : ∀ i j, G.edge i j = true → Same (c.cross i j []) b)
    (s : List V) (hs : s.Nodup) :
    Same (c.relative s) ((a.power s.length).mul (b.power (edgeCount G s))) :=
  (c.factorization loc s hs).trans
    ((c.uniform_sites ha s).mul (c.uniform_bonds hb s))

end Count

open Count

/-- Links from a list s to a list t. When s and t are disjoint,
this counts each crossing exactly once. -/
def crossings (G : Geometry V) : List V → List V → Nat
  | [], _ => 0
  | i :: s, t => degreeIn G i t + crossings G s t

variable (G : Geometry V)

theorem degree_append (i : V) (s t : List V) :
    degreeIn G i (s ++ t) = degreeIn G i s + degreeIn G i t := by
  induction s with
  | nil => simp [degreeIn]
  | cons j s ih =>
    cases h : G.edge i j <;> simp [degreeIn, h, ih] <;> omega

theorem crossings_cons (i : V) (s t : List V) :
    crossings G s (i :: t) = degreeIn G i s + crossings G s t := by
  induction s with
  | nil => simp [crossings, degreeIn]
  | cons j s ih =>
    cases h : G.edge i j <;>
      simp [crossings, ih, degreeIn, G.symm j i, h] <;> omega

theorem total_internal (s : List V) :
    crossings G s s = 2 * edgeCount G s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [crossings, crossings_cons, ih, edgeCount]
    simp [degreeIn, G.loopless]
    omega

theorem crossings_append (s t u : List V) :
    crossings G s (t ++ u) = crossings G s t + crossings G s u := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [crossings, degree_append, ih]
    omega

theorem internal_append (s t : List V) :
    edgeCount G (s ++ t) = edgeCount G s + edgeCount G t + crossings G s t := by
  induction s with
  | nil => simp [crossings, edgeCount]
  | cons i s ih =>
    simp only [List.cons_append, edgeCount, degree_append, ih, crossings]
    omega

theorem regular_sum (s t : List V) (d : Nat)
    (hd : ∀ i, i ∈ s → degreeIn G i t = d) :
    crossings G s t = d * s.length := by
  induction s with
  | nil => simp [crossings]
  | cons i s ih =>
    have hi := hd i List.mem_cons_self
    have hs := ih (fun j hj => hd j (List.mem_cons_of_mem i hj))
    rw [crossings, hi, hs, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- For a partition V = s ++ t, marked and unmarked respectively,
each marked site has six neighbors. Internal edges use two incidences. -/
theorem six_incidence (s t : List V)
    (hd : ∀ i, i ∈ s → degreeIn G i (s ++ t) = 6) :
    6 * s.length = 2 * edgeCount G s + crossings G s t := by
  rw [← regular_sum G s (s ++ t) 6 hd, crossings_append, total_internal]

theorem half_boundary (s t : List V)
    (hd : ∀ i, i ∈ s → degreeIn G i (s ++ t) = 6) :
    crossings G s t = 2 * (3 * s.length - edgeCount G s) := by
  have := six_incidence G s t hd
  omega

/-- Reciprocal on positive rational pairs. -/
def Ratio.inv (x : Ratio) : Ratio := ⟨x.den,x.num,x.den_pos,x.num_pos⟩

/-- The boundary coordinates use t = a*b³ and y = 1/b. -/
theorem boundary_change (a b : Ratio) (m e p : Nat)
    (h : e + p = 3 * m) :
    Same ((a.power m).mul (b.power e))
      (((a.mul (b.power 3)).power m).mul (b.inv.power p)) := by
  have hn : (b.num ^ 3) ^ m = b.num ^ e * b.num ^ p := by
    rw [← Nat.pow_mul, ← h, Nat.pow_add]
  have hd : (b.den ^ 3) ^ m = b.den ^ e * b.den ^ p := by
    rw [← Nat.pow_mul, ← h, Nat.pow_add]
  simp only [Same, mul, power, Ratio.inv, Nat.mul_pow, hn, hd]
  ac_rfl

theorem cubic_weight (c : Count V) (loc : c.Local G)
    (a b : Ratio) (ha : ∀ i, Same (c.site i) a)
    (hb : ∀ i j, G.edge i j = true → Same (c.cross i j []) b)
    (s t : List V) (hs : s.Nodup)
    (hd : ∀ i, i ∈ s → degreeIn G i (s ++ t) = 6) :
    Same (c.relative s)
      (((a.mul (b.power 3)).power s.length).mul
        (b.inv.power (crossings G s t / 2))) := by
  refine (c.uniform_factorization loc a b ha hb s hs).trans (boundary_change a b _ _ _ ?_)
  have := six_incidence G s t hd
  omega

/-- The marked spins are −1, the unmarked spins +1. -/
def spinSum (s t : List V) : Int := (t.length : Int) - s.length

/-- Equal endpoints contribute +1 and opposite endpoints contribute −1. -/
def bondSum (s t : List V) : Int :=
  (edgeCount G s : Int) + edgeCount G t - crossings G s t

/-- Coefficient identity for the spin representation. Write A = log a
and D = log b. Multiply the first equation by A and the second by D,
then add. This gives 4 log(W/W₀) = D (bondSum - M) - 2(A+3D)(spinSum - N),
where M and N are the full edge and vertex counts. No real analysis is
used in these integer identities. -/
theorem spin_coefficients (s t : List V)
    (hd : ∀ i, i ∈ s → degreeIn G i (s ++ t) = 6) :
    (4 * (s.length : Int) = -2 * (spinSum s t - (s ++ t).length)) ∧
    (4 * (edgeCount G s : Int) = bondSum G s t - edgeCount G (s ++ t)
      - 6 * (spinSum s t - (s ++ t).length)) := by
  have := six_incidence G s t hd
  rw [spinSum, bondSum, List.length_append, internal_append]
  omega

theorem Ratio.Same.cancel {x y u v : Ratio} (h : Same (x.mul y) (u.mul v))
    (e : Same y v) : Same x u := by
  have hh := h.trans ((Same.refl u).mul e.symm)
  simp only [Same, Ratio.mul] at hh
  unfold Same
  apply Nat.mul_left_cancel (Nat.mul_pos y.num_pos y.den_pos)
  calc
    _ = x.num * y.num * (u.den * y.den) := by ac_rfl
    _ = _ := hh
    _ = _ := by ac_rfl

namespace Count

/-- The uniform binary count law, with no locality assumption. -/
def Uniform (c : Count V) (a b : Ratio) : Prop := ∀ s : List V, s.Nodup →
    Same (c.relative s) ((a.power s.length).mul (b.power (edgeCount G s)))

variable {G} {c : Count V} {a b : Ratio}

/-- The uniform law makes the gain equal to a*b^k, where k counts
already-marked neighbors. -/
theorem Uniform.gain (w : c.Uniform G a b) (i : V) (s : List V)
    (hi : i ∉ s) (hs : s.Nodup) :
    Same (c.gain i s) (a.mul (b.power (degreeIn G i s))) := by
  have left : Same ((c.gain i s).mul (c.relative s)) (c.relative (i::s)) := by
    simp only [Same, relative, Count.gain, mul]
    ac_rfl
  apply Same.cancel _ (w s hs)
  refine (left.trans (w (i::s) (List.nodup_cons.mpr ⟨hi,hs⟩))).trans ?_
  simp only [Same, mul, power, edgeCount, List.length_cons, Nat.pow_succ', Nat.pow_add]
  ac_rfl

theorem Uniform.locality (w : c.Uniform G a b) : c.Local G := by
  intro i j s hij hi hj hs hn
  have step := w.gain i (j::s) (by simp [hij, hi]) (List.nodup_cons.mpr ⟨hj,hs⟩)
  simp only [degreeIn, hn, Bool.false_eq_true, if_false] at step
  exact step.trans (w.gain i s hi hs).symm

theorem Uniform.site (w : c.Uniform G a b) (i : V) : Same (c.site i) a := by
  have step := w.gain i [] (by simp) (by simp)
  refine step.trans ?_
  simp [Same,mul,power,degreeIn]

theorem Uniform.edge (w : c.Uniform G a b) (i j : V) (he : G.edge i j = true) :
    Same (c.cross i j []) b := by
  have hij : i ≠ j := by
    intro h
    rw [h, G.loopless] at he
    contradiction
  have step := w.gain i [j] (by simp [hij]) (by simp)
  have first : Same ((c.cross i j []).mul (c.site i)) (c.gain i [j]) := by
    simp only [Same,mul,cross,Count.site,Count.gain]
    ac_rfl
  apply Same.cancel _ (w.site i)
  refine (first.trans step).trans ?_
  simp only [Same,mul,degreeIn,he,if_true,power,Nat.zero_add,Nat.pow_one]
  ac_rfl

/-- Necessary and sufficient recognition criterion. -/
theorem uniform_iff (G : Geometry V) (c : Count V) (a b : Ratio) :
    c.Uniform G a b ↔ c.Local G ∧ (∀ i, Same (c.site i) a) ∧
      (∀ i j, G.edge i j = true → Same (c.cross i j []) b) := by
  constructor
  · intro w
    exact ⟨w.locality, w.site, w.edge⟩
  · rintro ⟨loc, ha, hb⟩
    exact c.uniform_factorization loc a b ha hb

end Count

namespace Count

variable {G : Geometry V} {c : Count V} {a b : Ratio}

/-- At every allowed background the uniform law has exactly factor b
on edges and factor one elsewhere. -/
theorem Uniform.cross_all (w : c.Uniform G a b)
    (i j : V) (s : List V) (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) (hs : s.Nodup) :
    Same (c.cross i j s) (if G.edge i j then b else one) := by
  cases h : G.edge i j with
  | false => exact c.cross_nonedge w.locality i j s hij hi hj hs h
  | true =>
    exact (c.edge_constant w.locality i j s hij hi hj hs h).trans (w.edge i j h)

/-- Equality with the nonuniform product of singleton and edge factors. -/
def Factorized (c : Count V) (G : Geometry V) : Prop :=
  ∀ s : List V, s.Nodup → Same (c.relative s) ((c.sites s).mul (c.bonds G s))

theorem Factorized.gain_formula (f : c.Factorized G)
    (i : V) (s : List V) (hi : i ∉ s) (hs : s.Nodup) :
    Same (c.gain i s) ((c.site i).mul (c.links G i s)) := by
  have left : Same ((c.gain i s).mul (c.relative s)) (c.relative (i::s)) := by
    simp only [Same,relative,gain,mul]
    ac_rfl
  apply Same.cancel _ (f s hs)
  refine (left.trans (f (i::s) (List.nodup_cons.mpr ⟨hi,hs⟩))).trans ?_
  simp only [Same, sites, bonds, mul]
  ac_rfl

/-- A nonuniform product also determines the cross-ratios on *all* pairs. -/
theorem Factorized.cross_all (f : c.Factorized G)
    (i j : V) (s : List V) (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) (hs : s.Nodup) :
    Same (c.cross i j s) (c.bond G i j) := by
  have left : Same ((c.cross i j s).mul (c.gain i s)) (c.gain i (j::s)) := by
    simp only [Same,cross,gain,mul]
    ac_rfl
  apply Same.cancel _ (f.gain_formula i s hi hs)
  refine (left.trans (f.gain_formula i (j::s) (by simp [hij, hi])
    (List.nodup_cons.mpr ⟨hj,hs⟩))).trans ?_
  simp only [Same,links,mul]
  ac_rfl

/-- Triangle-free recognition in both directions, with varying factors. -/
theorem factorized_iff (G : Geometry V) (c : Count V) :
    c.Factorized G ↔ c.Local G := by
  constructor
  · intro f i j s hij hi hj hs hn
    simpa [Same,cross,bond,one,hn,gain] using f.cross_all i j s hij hi hj hs
  · intro loc
    exact c.factorization loc

end Count

end R2D.A265
