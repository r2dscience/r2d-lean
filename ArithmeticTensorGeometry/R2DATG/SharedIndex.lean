import R2DATG.Direction

/-!
# Shared indices from a joint compatibility test

The sites are an arbitrary list of ordered peer pairs. The two peers within
one pair are at the same site. Each tests the same direction. A site allows
a subset of six directions, encoded by the low six bits of a natural number.
No geometric or asymptotic theorem is imported.
-/
namespace R2DATG.SharedIndex
open R2DATG.Direction

abbrev Site := Mark × Mark

def unitMask (b : Mark) : Nat := 2 ^ b.val

def code (u : Site) : Nat :=
  if rev u.1 = u.2 then 63 else unitMask (rev u.1) ||| unitMask (rev u.2)

def includes (s a : Nat) : Prop := a &&& s = a
instance (s a : Nat) : Decidable (includes s a) := inferInstanceAs (Decidable (a &&& s = a))

/-- The compact mask representation agrees with the original four-position test. -/
theorem code_correct : ∀ b p q : Mark,
    includes (code (p,q)) (unitMask b) ↔ mixed b p q = true := by
  decide +kernel

def atoms : List Nat := [1,2,4,8,16,32]
-- Pairs of complementary marks (1,32), (2,16), (4,8) cannot form a two-set.
def edges : List Nat := [3,5,9,17,6,10,34,20,36,24,40,48]
def kinds : List Nat := atoms ++ edges ++ [63]
def closed : List Nat := 0 :: kinds

theorem cardinalities : atoms.length = 6 ∧ kinds.length = 19 ∧
    atoms.Nodup ∧ kinds.Nodup ∧ atoms = (List.finRange 6).map unitMask := by decide

theorem all_kinds : ∀ p q : Mark, code (p,q) ∈ kinds := by decide

def allSites : List Site := (List.finRange 6).flatMap fun p =>
  (List.finRange 6).map fun q => (p,q)

theorem realized : ∀ a ∈ kinds, ∃ u ∈ allSites, code u = a := by
  decide +kernel

theorem inter_closed : ∀ a ∈ closed, ∀ b ∈ closed, a &&& b ∈ closed := by
  decide +kernel

def common : List Site → Nat
  | [] => 63
  | u :: us => code u &&& common us

theorem common_closed (xs : List Site) : common xs ∈ closed := by
  induction xs with
  | nil => decide
  | cons u xs ih => exact inter_closed _ (List.mem_cons_of_mem 0 (all_kinds u.1 u.2)) _ ih

theorem includes_inter (a b c : Nat) :
    includes (b &&& c) a ↔ includes b a ∧ includes c a := by
  unfold includes
  constructor
  · intro h
    have hb := congrArg (· &&& b) h
    have hc := congrArg (· &&& c) h
    dsimp only at hb hc
    rw [Nat.and_assoc, Nat.and_comm b c,
      Nat.and_assoc c b b, Nat.and_self, Nat.and_comm c b, h] at hb
    rw [Nat.and_assoc, Nat.and_assoc, Nat.and_self, h] at hc
    exact ⟨hb.symm, hc.symm⟩
  · rintro ⟨hb,hc⟩
    rw [← Nat.and_assoc,hb,hc]

theorem common_correct (b : Mark) (xs : List Site) :
    includes (common xs) (unitMask b) ↔ ∀ u ∈ xs, mixed b u.1 u.2 = true := by
  induction xs with
  | nil =>
    have h : ∀ i : Mark, includes 63 (unitMask i) := by decide
    exact iff_of_true (h b) (by simp)
  | cons u xs ih =>
    rcases u with ⟨p,q⟩
    rw [common, includes_inter, ih, code_correct]
    simp

/-- Each value is an integer. Summing unit contributions counts directions. -/
def ind (s a : Nat) : Int := if includes s a then 1 else 0

def count (s : Nat) : Int := (atoms.map (ind s)).sum
def yes (s : Nat) : Int := if s = 0 then 0 else 1
def coeff (a : Nat) : Int := if a = 63 then 7 else if a ∈ atoms then 1 else -1

def M (xs : List Site) := count (common xs)
def E (xs : List Site) := yes (common xs)

theorem support_check : ∀ s ∈ closed, (yes s = 1 ↔ 0 < count s) := by decide

theorem same_support (xs : List Site) : E xs = 1 ↔ 0 < M xs :=
  support_check _ (common_closed xs)

theorem signed_check : ∀ s ∈ closed,
    yes s = (kinds.map (fun a => coeff a * ind s a)).sum := by decide +kernel

def product : List Int → Int
  | [] => 1
  | v :: vs => v * product vs

/-- A diagonal tensor acted on at each site by a matrix of local columns.
    A row of inputs selects the corresponding entry of the resulting tensor. -/
def expansion {α : Type} (basis : List Nat) (w : Nat → Int)
    (column : α → Nat → Int) (xs : List α) : Int :=
  (basis.map fun a => w a * product (xs.map (fun x => column x a))).sum

def Z (u : Site) (a : Nat) : Int := ind (code u) a

theorem local_product (a : Nat) (ha : a ∈ kinds) (xs : List Site) :
    ind (common xs) a = product (xs.map (fun u => Z u a)) := by
  induction xs with
  | nil =>
    have h : ∀ i ∈ kinds, ind 63 i = 1 := by decide
    exact h _ ha
  | cons u xs ih =>
    rw [common, List.map_cons, product, ← ih]
    simp only [Z, ind, includes_inter]
    by_cases hb : includes (code u) a <;> by_cases hc : includes (common xs) a <;> simp [hb,hc]

theorem six (xs : List Site) : M xs = expansion atoms (fun _ => 1) Z xs := by
  unfold M count expansion
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [Int.one_mul, local_product a (by simp [kinds, ha])]

theorem nineteen (xs : List Site) : E xs = expansion kinds coeff Z xs := by
  unfold E expansion
  rw [signed_check _ (common_closed xs)]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [local_product _ ha]

/-! ## Recovering the diagonal

A dual row applied locally to one column gives the Kronecker delta.
For the nineteen classes we use the inverse inclusion matrix, with each
pair represented by an actual context. No assumption of a common label
visible in an unrestricted context is needed.
-/

def delta (i j : Nat) : Int := if i = j then 1 else 0

/-- A representative is used only on the 19 masks in kinds. -/
def representative (s : Nat) : Site :=
  (allSites.find? (fun u => code u == s)).getD (0,0)

theorem section_code : ∀ s ∈ kinds, code (representative s) = s := by decide +kernel

theorem singleton_columns : ∀ s ∈ atoms, ∀ a ∈ atoms, ind s a = delta s a := by decide

/-- Möbius inverse of the inclusion matrix of the 19 nonempty types. -/
def inverse (i s : Nat) : Int :=
  if i = s then 1 else
  if includes i s then
    if i = 63 ∧ s ∈ atoms then 3 else -1
  else 0

set_option maxHeartbeats 6000000 in
theorem inverse_check : ∀ i ∈ kinds, ∀ a ∈ kinds,
    (kinds.map (fun s => inverse i s * ind s a)).sum = delta i a := by
  decide +kernel

theorem dual_nineteen (i a : Nat) (hi : i ∈ kinds) (ha : a ∈ kinds) :
    (kinds.map (fun s => inverse i s * Z (representative s) a)).sum = delta i a := by
  exact inverse_check i hi a ha

theorem dual_six (i a : Nat) (hi : i ∈ atoms) (ha : a ∈ atoms) :
    Z (representative i) a = delta i a := by
  have hi' : i ∈ kinds := by simp [kinds,hi]
  rw [Z,section_code i hi',singleton_columns i hi a ha]

theorem delta_prod (a : Nat) (xs : List Nat) :
    product (xs.map fun i => delta i a) = if ∀ i ∈ xs, i = a then 1 else 0 := by
  induction xs with
  | nil => simp [product]
  | cons i xs ih =>
    rw [List.map_cons, product, ih]
    by_cases h : i = a <;> simp [delta,h]

theorem pick (basis : List Nat) (nd : basis.Nodup) (i : Nat) (hi : i ∈ basis)
    (f : Nat → Int) :
    (basis.map (fun a => delta i a * f a)).sum = f i := by
  induction basis with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with h | h
    · subst i
      have hz : (bs.map (fun a => delta b a * f a)) = bs.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro a ha
        have : b ≠ a := by rintro rfl; exact hb ha
        simp [delta,this]
      have hzero : ∀ l : List Nat, (l.map (fun _ => (0 : Int))).sum = 0 := by
        intro l; induction l <;> simp_all
      rw [hz,hzero]; simp [delta]
    · have : i ≠ b := by rintro rfl; exact hb h
      rw [ih hn h]
      simp [delta,this]

/-- When the columns restrict to delta functions, the tensor's nonzero
entries are exactly the prescribed diagonal weights. -/
theorem diagonal (basis : List Nat) (nd : basis.Nodup) (w : Nat → Int)
    (v : Nat → Nat → Int) (h : ∀ i ∈ basis, ∀ a ∈ basis, v i a = delta i a)
    (i : Nat) (xs : List Nat) (hi : i ∈ basis) (hx : ∀ j ∈ xs, j ∈ basis) :
    expansion basis w v (i::xs) = if ∀ j ∈ xs, j = i then w i else 0 := by
  unfold expansion
  have hh : ∀ a ∈ basis, w a * product ((i :: xs).map (fun x => v x a)) =
      delta i a * (w a * product (xs.map (fun x => delta x a))) := by
    intro a ha
    have he : xs.map (fun x => v x a) = xs.map (fun x => delta x a) :=
      List.map_congr_left (fun j hj => h j (hx j hj) a ha)
    rw [List.map_cons,product,h i hi a ha,he,Int.mul_left_comm]
  rw [List.map_congr_left hh, pick _ nd i hi, delta_prod]
  split <;> simp

/-- Select one context isolating each of the six directions at every site. -/
theorem recover_six (i : Nat) (xs : List Nat) (hi : i ∈ atoms)
    (hx : ∀ j ∈ xs, j ∈ atoms) :
    M ((i::xs).map representative) = if ∀ j ∈ xs, j = i then 1 else 0 := by
  rw [six]
  have h := diagonal atoms cardinalities.2.2.1 (fun _ => 1)
    (fun j a => Z (representative j) a) (fun j hj a ha => dual_six j a hj ha) i xs hi hx
  simpa only [expansion,List.map_map,Function.comp_def] using h

/-! The following acts directly on a tensor given by its entries. At each
site we select the 19 representatives and apply a row of the inverse matrix.
All sums and products are over integers. Only the final rescaling uses 1/7. -/
def transform (t : List Site → Int) : List Nat → Int
  | [] => t []
  | i::xs => (kinds.map fun s =>
      inverse i s * transform (fun ys => t (representative s :: ys)) xs).sum

private theorem sumDistrib (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sumZero (l : List Nat) : (l.map (fun _ => (0 : Int))).sum = 0 := by
  induction l <;> simp_all

private theorem swap (l k : List Nat) (f : Nat → Nat → Int) :
    (l.map (fun x => (k.map (f x)).sum)).sum =
    (k.map (fun y => (l.map (fun x => f x y)).sum)).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, sumZero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sumDistrib]

private theorem factorL (l : List Nat) (b : Int) (f : Nat → Int) :
    b * (l.map f).sum = (l.map (fun x => b * f x)).sum := by
  induction l <;> simp_all [Int.mul_add]

private theorem factorR (l : List Nat) (b : Int) (f : Nat → Int) :
    (l.map f).sum * b = (l.map (fun x => f x * b)).sum := by
  induction l <;> simp_all [Int.add_mul]

def pulled (i a : Nat) : Int :=
  (kinds.map (fun s => inverse i s * Z (representative s) a)).sum

theorem transform_expansion (xs : List Nat) (w : Nat → Int) :
    transform (expansion kinds w Z) xs = expansion kinds w pulled xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons i xs ih =>
    have hp (s : Nat) : (fun ys => expansion kinds w Z (representative s :: ys)) =
        expansion kinds (fun a => w a * Z (representative s) a) Z := by
      funext ys
      simp only [expansion,List.map_cons,product,Int.mul_assoc]
    rw [transform]
    simp only [hp,ih]
    unfold expansion
    simp only [List.map_cons,product,factorL]
    rw [swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [pulled,← Int.mul_assoc,factorL,factorR]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm]

theorem weighted_nineteen (i : Nat) (xs : List Nat) (hi : i ∈ kinds)
    (hx : ∀ j ∈ xs, j ∈ kinds) :
    transform E (i::xs) = if ∀ j ∈ xs, j = i then coeff i else 0 := by
  rw [show E = expansion kinds coeff Z from funext nineteen, transform_expansion]
  exact diagonal kinds cardinalities.2.2.2.1 coeff pulled
    (fun j hj a ha => dual_nineteen j a hj ha) i xs hi hx

/-- A cleared-denominator identity. The local multiplier 7 / coeff(i)
is an integer. Dividing one site by 7 over the rationals recovers D(19). -/
theorem recover_nineteen (i : Nat) (xs : List Nat) (hi : i ∈ kinds)
    (hx : ∀ j ∈ xs, j ∈ kinds) :
    (7 / coeff i) * transform E (i::xs) =
      7 * (if ∀ j ∈ xs, j = i then 1 else 0) := by
  have h : ∀ a ∈ kinds, (7 / coeff a) * coeff a = 7 := by decide
  rw [weighted_nineteen i xs hi hx]
  split <;> simp [h i hi]

end R2DATG.SharedIndex
