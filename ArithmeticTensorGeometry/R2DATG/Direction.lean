import Std

/-!
# Four positions and marked returns

The six marks are the six two-element subsets of four positions. A mark
names an orientation of a completed return. Peer tests use a marked stage,
not both stages pooled. An extra enclosing condition allows iteration on a
fixed ordered tree of triples. All finite checks use the Lean kernel.
-/

namespace R2DATG.Direction

abbrev Mark := Fin 6
abbrev Position := Fin 4
abbrev Triple := Mark × Mark × Mark

/-- In order, 12, 13, 14, 23, 24, 34. Positions are indexed from zero. -/
def pair : Mark → Position × Position
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,3)

def rev (a : Mark) : Mark := ⟨5 - a.val, by omega⟩

def bit (i : Position) (a : Mark) : Int :=
  if i = (pair a).1 ∨ i = (pair a).2 then 1 else 0

theorem reverse_twice : ∀ a, rev (rev a) = a := by decide

theorem reverse_bit : ∀ i a, bit i (rev a) = 1 - bit i a := by decide

/-- These counts use every slot, including repeated equal marks. -/
def total (i : Position) (xs : List Mark) : Int := (xs.map (bit i)).sum

def net (a : Mark) (xs : List Mark) : Int :=
  (xs.count a : Int) - xs.count (rev a)

theorem net_append (a : Mark) (xs ys : List Mark) :
    net a (xs ++ ys) = net a xs + net a ys := by
  simp only [net, List.count_append, Int.natCast_add]
  omega

private theorem local_contribution : ∀ a b : Mark,
    net a [b] =
      bit (pair a).1 b + bit (pair a).2 b - 1 := by decide

/-- D_ij = x_i + x_j - r, for arbitrary lists and every reference orientation. -/
theorem net_from_totals (a : Mark) (xs : List Mark) :
    net a xs = total (pair a).1 xs + total (pair a).2 xs - xs.length := by
  induction xs with
  | nil => simp [total, net]
  | cons b xs ih =>
    rw [show b :: xs = [b] ++ xs from rfl, net_append, ih]
    rw [local_contribution]
    simp only [List.singleton_append, total, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem reverse_total (i : Position) (xs : List Mark) :
    total i (xs.map rev) = (xs.length : Int) - total i xs := by
  induction xs with
  | nil => simp [total]
  | cons b xs ih =>
    simp only [total, List.map_cons, List.sum_cons, reverse_bit, List.length_cons] at *
    omega

theorem total_sum (xs : List Mark) :
    total 0 xs + total 1 xs + total 2 xs + total 3 xs = 2 * (xs.length : Int) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have h : ∀ b : Mark, bit 0 b + bit 1 b + bit 2 b + bit 3 b = 2 := by decide
    specialize h a
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Coordinate form of R₄ = J / 2 - I, with the denominator cleared. -/
theorem reversal_matrix (i : Position) (xs : List Mark) :
    2 * total i (xs.map rev) =
      total 0 xs + total 1 xs + total 2 xs + total 3 xs - 2 * total i xs := by
  rw [reverse_total, total_sum]
  omega

/-- All four switches occur both on and off. -/
def mixed (a b c : Mark) : Bool :=
  decide (∀ i : Position,
    1 ≤ bit i a + bit i b + bit i c ∧ bit i a + bit i b + bit i c ≤ 2)

/-- Candidate output, used only on admissible triples. -/
def output (a b c : Mark) : Mark :=
  if rev a = b then c else if rev a = c then b else a

theorem mixed_iff_cancel : ∀ a b c : Mark, mixed a b c = true ↔
    rev a = b ∨ rev a = c ∨ rev b = c := by decide +kernel

/-- The positions seen twice determine precisely the output mark. -/
theorem output_iff : ∀ a b c d : Mark,
    (mixed a b c = true ∧ output a b c = d) ↔
      ∀ i : Position, bit i a + bit i b + bit i c = 1 + bit i d := by
  decide +kernel

theorem isolating_peers : ∀ a b : Mark,
    mixed a (rev b) (rev b) = true ↔ a = b := by decide

theorem universal_peers : ∀ a b : Mark, mixed a b (rev b) = true := by decide

/-- Equality of permission sets forces equality of marks. -/
theorem same_permissions (a b : Mark) :
    (∀ p q, mixed a p q = mixed b p q) ↔ a = b := by
  constructor
  · intro h
    apply (isolating_peers a b).mp
    rw [h]
    exact (isolating_peers b b).mpr rfl
  · rintro rfl p q
    rfl

theorem net_three (a b c d : Mark) (h : mixed a b c = true) :
    net d [a] + net d [b] + net d [c] = net d [output a b c] := by
  have eq := (output_iff a b c _).mp ⟨h, rfl⟩
  have h₁ := eq (pair d).1
  have h₂ := eq (pair d).2
  simp only [net_from_totals, total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil]
  omega


private def marks : List Mark := [0, 1, 2, 3, 4, 5]

private def triples : List Triple :=
  marks.flatMap fun a => marks.flatMap fun b => marks.map fun c => (a,b,c)

private theorem mem_triples (a b c : Mark) : (a,b,c) ∈ triples := by
  have all : ∀ d : Mark, d ∈ marks := by decide
  exact List.mem_flatMap.mpr ⟨a, all a,
    List.mem_flatMap.mpr ⟨b, all b, List.mem_map.mpr ⟨c, all c, rfl⟩⟩⟩

/-- Ordered realizations at a single node. Use the proved opposite-pair test. -/
def fiber (d : Mark) : List Triple :=
  triples.filter fun (a,b,c) =>
    (rev a == b || rev a == c || rev b == c) && output a b c == d

theorem mem_fiber (a b c d : Mark) : (a,b,c) ∈ fiber d ↔
    mixed a b c = true ∧ output a b c = d := by
  simp only [fiber, List.mem_filter, mem_triples, true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, mixed_iff_cancel, or_assoc]

theorem fiber_size : ∀ d, (fiber d).length = 15 := by decide +kernel
theorem fiber_nodup : ∀ d, (fiber d).Nodup := by decide +kernel

/-- No slot is constrained to a single identity. -/
theorem every_slot (d a : Mark) :
    (a,rev a,d) ∈ fiber d ∧ (rev a,a,d) ∈ fiber d ∧ (rev a,d,a) ∈ fiber d := by
  simp only [mem_fiber]
  revert d a
  decide +kernel

theorem slot_profile : ∀ d a : Mark,
    let n : Nat := if a = d then 6 else if a = rev d then 1 else 2
    ((fiber d).map Prod.fst).count a = n ∧
    ((fiber d).map (fun t => t.2.1)).count a = n ∧
    ((fiber d).map (fun t => t.2.2)).count a = n := by
  decide +kernel


/-! ### Finite iteration on a prescribed grouping -/

inductive Tree where
  | leaf : Mark → Tree
  | branch : Tree → Tree → Tree → Tree

def root : Tree → Mark
  | .leaf a => a
  | .branch x y z => output (root x) (root y) (root z)

def leaves : Tree → List Mark
  | .leaf a => [a]
  | .branch x y z => leaves x ++ leaves y ++ leaves z

/-- The grouping is fixed. Every internal triple satisfies the mixed-switch test. -/
def valid : Nat → Tree → Prop
  | 0, .leaf _ => True
  | h+1, .branch x y z =>
    valid h x ∧ valid h y ∧ valid h z ∧ mixed (root x) (root y) (root z) = true
  | _, _ => False

theorem leaf_count (h : Nat) (t : Tree) (ht : valid h t) :
    (leaves t).length = 3 ^ h := by
  induction h generalizing t with
  | zero => cases t <;> simp_all [valid, leaves]
  | succ h ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | branch x y z =>
      obtain ⟨hx,hy,hz,_⟩ := ht
      rw [leaves, List.length_append, List.length_append, ih x hx, ih y hy, ih z hz, Nat.pow_succ]
      omega

theorem recursive_direction (h : Nat) (t : Tree) (ht : valid h t) (a : Mark) :
    net a (leaves t) = net a [root t] := by
  induction h generalizing t with
  | zero => cases t <;> simp_all [valid, root, leaves]
  | succ h ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | branch x y z =>
      obtain ⟨hx,hy,hz,hm⟩ := ht
      rw [leaves, net_append, net_append, ih x hx, ih y hy, ih z hz]
      exact net_three _ _ _ _ hm

private def combine (xs ys zs : List Tree) : List Tree :=
  xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => Tree.branch x y z

private theorem mem_combine (xs ys zs : List Tree) (x y z : Tree) :
    Tree.branch x y z ∈ combine xs ys zs ↔ x ∈ xs ∧ y ∈ ys ∧ z ∈ zs := by
  simp [combine, List.mem_flatMap, List.mem_map, and_assoc, and_left_comm, and_comm]

private theorem distinct_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (dx : xs.Nodup) (df : ∀ a, (f a).Nodup)
    (disjoint : ∀ a b t, t ∈ f a → t ∈ f b → a = b) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun a _ => df a
  · apply List.Pairwise.imp _ dx
    intro a b ne t ht u hu e
    subst u
    exact ne (disjoint a b t ht hu)

private theorem distinct_combine (xs ys zs : List Tree)
    (dx : xs.Nodup) (dy : ys.Nodup) (dz : zs.Nodup) :
    (combine xs ys zs).Nodup := by
  unfold combine
  apply distinct_flatMap dx
  · intro x
    apply distinct_flatMap dy
    · intro y
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ dz
      intro a b ne e
      exact ne (Tree.branch.inj e).2.2
    · intro y v t ht hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨_,_,e⟩ := List.mem_map.mp hu
      exact (Tree.branch.inj e).2.1.symm
  · intro x u t ht hu
    obtain ⟨_,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_,e⟩ := List.mem_map.mp hu
    exact (Tree.branch.inj e).1.symm

private theorem uniform_length {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (hf : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem combine_length (xs ys zs : List Tree) :
    (combine xs ys zs).length = xs.length * (ys.length * zs.length) := by
  apply uniform_length
  intro x
  apply uniform_length
  intro y
  exact List.length_map _

/-- Full ordered histories for a specified root. Once the three child marks
are fixed, the enclosure allows all combinations of the three subtrees. -/
def trees : Nat → Mark → List Tree
  | 0, d => [.leaf d]
  | h+1, d =>
    (fiber d).flatMap fun t =>
      combine (trees h t.1) (trees h t.2.1) (trees h t.2.2)

theorem trees_spec (h : Nat) (d : Mark) (t : Tree) :
    t ∈ trees h d ↔ valid h t ∧ root t = d := by
  induction h generalizing d t with
  | zero => cases t <;> simp [trees, valid, root]
  | succ h ih =>
    cases t with
    | leaf a =>
      simp [trees, valid, combine, List.mem_flatMap, List.mem_map]
    | branch x y z =>
      rw [trees, List.mem_flatMap]
      constructor
      · rintro ⟨⟨a,b,c⟩, hmem, ht⟩
        rw [mem_combine, ih, ih, ih] at ht
        obtain ⟨⟨hx,rfl⟩,⟨hy,rfl⟩,hz,rfl⟩ := ht
        obtain ⟨hm,ho⟩ := (mem_fiber _ _ _ _).mp hmem
        exact ⟨⟨hx,hy,hz,hm⟩,ho⟩
      · rintro ⟨⟨hx,hy,hz,hm⟩,ho⟩
        refine ⟨(root x,root y,root z), (mem_fiber _ _ _ _).mpr ⟨hm,ho⟩, ?_⟩
        rw [mem_combine, ih, ih, ih]
        exact ⟨⟨hx,rfl⟩,⟨hy,rfl⟩,hz,rfl⟩

theorem trees_nodup (h : Nat) (d : Mark) : (trees h d).Nodup := by
  induction h generalizing d with
  | zero => simp [trees]
  | succ h ih =>
    rw [trees]
    apply distinct_flatMap (fiber_nodup d)
    · intro t
      exact distinct_combine _ _ _ (ih _) (ih _) (ih _)
    · rintro ⟨a,b,c⟩ ⟨p,q,r⟩ t ht hu
      cases t with
      | leaf a => simp [combine, List.mem_flatMap, List.mem_map] at ht
      | branch x y z =>
        rw [mem_combine, trees_spec, trees_spec, trees_spec] at ht hu
        obtain ⟨⟨_,ha⟩,⟨_,hb⟩,_,hc⟩ := ht
        obtain ⟨⟨_,hp⟩,⟨_,hq⟩,_,hr⟩ := hu
        exact Prod.ext (ha.symm.trans hp) (Prod.ext (hb.symm.trans hq) (hc.symm.trans hr))

private def nodes : Nat → Nat
  | 0 => 0
  | h+1 => 1 + nodes h * 3

private theorem nodes_formula (h : Nat) : 2 * nodes h + 1 = 3 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [nodes, Nat.pow_succ, ← ih]
    omega

private theorem trees_length (h : Nat) (d : Mark) :
    (trees h d).length = 15 ^ nodes h := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    rw [trees, nodes, Nat.pow_add, Nat.pow_mul, Nat.pow_one, ← fiber_size d]
    apply uniform_length
    intro t
    rw [combine_length, ih, ih, ih, fiber_size]
    simp [Nat.pow_succ, Nat.mul_assoc]

/-- Each permitted ordered tree occurs exactly once by trees_spec and trees_nodup. -/
theorem recursive_count (h : Nat) (d : Mark) :
    (trees h d).length = 15 ^ ((3 ^ h - 1) / 2) := by
  rw [trees_length, ← nodes_formula]
  have e : (2 * nodes h + 1 - 1) / 2 = nodes h := by omega
  rw [e]


/-- A path through a full ternary tree, from the root to a leaf. -/
def follow : Tree → List (Fin 3) → Option Mark
  | .leaf a, [] => some a
  | .branch x _ _, 0 :: p => follow x p
  | .branch _ y _, 1 :: p => follow y p
  | .branch _ _ z, 2 :: p => follow z p
  | _, _ => none

private theorem realizable (h : Nat) (d : Mark) :
    ∃ t, valid h t ∧ root t = d := by
  have pos : 0 < (trees h d).length := by
    rw [recursive_count]
    exact Nat.pow_pos (by decide)
  exact ⟨_, (trees_spec h d _).mp (List.get_mem _ ⟨0, pos⟩)⟩

private theorem branch_valid {h : Nat} {x y z : Tree} {a b c d : Mark}
    (hx : valid h x ∧ root x = a) (hy : valid h y ∧ root y = b)
    (hz : valid h z ∧ root z = c) (hm : (a,b,c) ∈ fiber d) :
    valid (h+1) (.branch x y z) ∧ root (.branch x y z) = d := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  obtain ⟨hz,rfl⟩ := hz
  obtain ⟨mix,ho⟩ := (mem_fiber _ _ _ _).mp hm
  exact ⟨⟨hx,hy,hz,mix⟩,ho⟩

private theorem extend_path (p : List (Fin 3)) (a d : Mark) (i : Fin 3)
    (ex : ∃ t, (valid p.length t ∧ root t = a) ∧ follow t p = some a) :
    ∃ t, (valid (p.length+1) t ∧ root t = d) ∧ follow t (i::p) = some a := by
  obtain ⟨x,hx,hp⟩ := ex
  obtain ⟨y,hy⟩ := realizable p.length (rev a)
  obtain ⟨z,hz⟩ := realizable p.length d
  obtain ⟨h₀,h₁,h₂⟩ := every_slot d a
  match i with
  | 0 => exact ⟨.branch x y z, branch_valid hx hy hz h₀, hp⟩
  | 1 => exact ⟨.branch y x z, branch_valid hy hx hz h₁, hp⟩
  | 2 => exact ⟨.branch y z x, branch_valid hy hz hx h₂, hp⟩

/-- At every positive depth, each single leaf admits every orientation for
a given root. The other leaves may need to change with it. -/
theorem recursive_every_slot (p : List (Fin 3)) (i : Fin 3) (d a : Mark) :
    ∃ t, t ∈ trees (p.length + 1) d ∧ follow t (i::p) = some a := by
  simp only [trees_spec]
  apply extend_path
  induction p with
  | nil => exact ⟨.leaf a, ⟨True.intro,rfl⟩,rfl⟩
  | cons j p ih => exact extend_path p a a j ih


/-! ### A failure of recovery at every larger even size

The base triples are (123,145,456) and (124,135,456). To grow the number of
positions, add an opposite pair of columns to both triples. The first two
rows start with 10 and the third starts with 01. This constructs one
interior profile per size and keeps the chosen reversal pair distinct.
-/

namespace Larger

abbrev Row := List Bool

def half (k : Nat) (a : Row) : Prop := a.length = 2 * k ∧ a.count true = k

def totals : Row → Row → Row → List Nat
  | a::as, b::bs, c::cs => (a.toNat + b.toNat + c.toNat) :: totals as bs cs
  | _,_,_ => []

def excess (a : Row) (h : List Row) : Int :=
  (h.count a : Int) - h.count (a.map Bool.not)

private def pad (a : Row) : Row := true :: false :: a
private def opp (a : Row) : Row := false :: true :: a

private theorem pad_half {k : Nat} {a : Row} (h : half k a) :
    half (k+1) (pad a) ∧ half (k+1) (opp a) := by
  obtain ⟨hl,hc⟩ := h
  simp [half, pad, opp, List.count_cons, hl, hc, Nat.mul_add, Nat.add_assoc]

private theorem pad_excess (a b c r : Row)
    (ha : a ≠ r.map Bool.not) (hb : b ≠ r.map Bool.not) (hc : c ≠ r) :
    excess (pad r) [pad a,pad b,opp c] = excess r [a,b,c] := by
  simp [excess, pad, opp, List.count_cons, beq_iff_eq, ha, hb, hc]

private theorem family (n : Nat) :
    ∃ a b c d e : Row,
      half (n+3) a ∧ half (n+3) b ∧ half (n+3) c ∧
      half (n+3) d ∧ half (n+3) e ∧
      totals a b c = totals d e c ∧
      (∀ v ∈ totals a b c, v = 1 ∨ v = 2) ∧
      excess a [a,b,c] = 0 ∧ excess a [d,e,c] = -1 ∧
      a ≠ a.map Bool.not ∧ b ≠ a.map Bool.not ∧ c ≠ a ∧
      d ≠ a.map Bool.not ∧ e ≠ a.map Bool.not := by
  induction n with
  | zero =>
    refine ⟨[true,true,true,false,false,false], [true,false,false,true,true,false],
      [false,false,false,true,true,true], [true,true,false,true,false,false],
      [true,false,true,false,true,false], ?_⟩
    unfold half
    decide
  | succ n ih =>
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,ht,hi,hx,hy,na,nb,nc,nd,ne⟩ := ih
    refine ⟨pad a,pad b,opp c,pad d,pad e,(pad_half ha).1,(pad_half hb).1,
      (pad_half hc).2,(pad_half hd).1,(pad_half he).1,?_,?_,
      (pad_excess a b c a na nb nc).trans hx,(pad_excess d e c a nd ne nc).trans hy,?_⟩
    · change 2::1::totals a b c = 2::1::totals d e c
      rw [ht]
    · change ∀ v ∈ 2::1::totals a b c, v = 1 ∨ v = 2
      intro v h
      rcases List.mem_cons.mp h with h|h
      · exact Or.inr h
      rcases List.mem_cons.mp h with h|h
      · exact Or.inl h
      exact hi v h
    · simp [pad, opp]

/-- At every even size 2k ≥ 6 there are two triples with the same switch
totals, each position on once or twice, but different net counts. -/
theorem beyond_four (k : Nat) (hk : 3 ≤ k) :
    ∃ a b c d e : Row,
      half k a ∧ half k b ∧ half k c ∧ half k d ∧ half k e ∧
      totals a b c = totals d e c ∧
      (∀ v ∈ totals a b c, v = 1 ∨ v = 2) ∧
      excess a [a,b,c] ≠ excess a [d,e,c] := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,ht,hi,hx,hy,_⟩ := family (k-3)
  rw [Nat.sub_add_cancel hk] at ha hb hc hd he
  exact ⟨a,b,c,d,e,ha,hb,hc,hd,he,ht,hi,by omega⟩

end Larger

/-! ### Which distinctions are needed for an exact completion test -/

def imbalance (i : Position) (xs : List Mark) : Int :=
  2 * total i xs - xs.length

theorem twice_net (a : Mark) (xs : List Mark) :
    2 * net a xs = imbalance (pair a).1 xs + imbalance (pair a).2 xs := by
  rw [net_from_totals]
  unfold imbalance
  omega

theorem first_imbalance (xs : List Mark) :
    imbalance 0 xs = net 0 xs + net 1 xs + net 2 xs := by
  simp only [imbalance, net_from_totals, pair]
  have h := total_sum xs
  omega

theorem same_direction_iff (xs ys : List Mark) :
    (∀ a, net a xs = net a ys) ↔ ∀ i, imbalance i xs = imbalance i ys := by
  constructor
  · intro h i
    have h₀ : imbalance 0 xs = imbalance 0 ys := by
      rw [first_imbalance, first_imbalance, h 0, h 1, h 2]
    let choose : Position → Mark := fun j => if j = 1 then 0 else if j = 2 then 1 else 2
    have possibilities : ∀ j : Position, j = 0 ∨ pair (choose j) = (0,j) := by
      unfold choose
      decide
    rcases possibilities i with rfl | ha
    · exact h₀
    have hx := twice_net (choose i) xs
    have hy := twice_net (choose i) ys
    rw [ha,h (choose i)] at hx
    rw [ha] at hy
    change 2 * net (choose i) ys = imbalance 0 xs + imbalance i xs at hx
    change 2 * net (choose i) ys = imbalance 0 ys + imbalance i ys at hy
    omega
  · intro h a
    have hx := twice_net a xs
    rw [h, h, ← twice_net a ys] at hx
    omega

/-- Equal on and off counts in the combined record. -/
def completes (xs zs : List Mark) : Prop :=
  ∀ i, imbalance i xs + imbalance i zs = 0

theorem complete_reverse (xs : List Mark) : completes xs (xs.map rev) := by
  intro i
  unfold imbalance
  rw [reverse_total, List.length_map]
  omega

/-- Testing all exterior lists of the first record's length suffices. -/
theorem same_completions_iff (xs ys : List Mark) :
    (∀ zs : List Mark, zs.length = xs.length → (completes xs zs ↔ completes ys zs)) ↔
      ∀ a, net a xs = net a ys := by
  rw [same_direction_iff]
  constructor
  · intro h i
    have hx := complete_reverse xs
    have hy := (h (xs.map rev) (List.length_map _)).mp hx
    specialize hx i
    specialize hy i
    omega
  · intro h zs _
    unfold completes
    simp only [h]

/-- Even one common balancing completion forces the same direction. -/
theorem common_completion {xs ys zs : List Mark}
    (hx : completes xs zs) (hy : completes ys zs) : ∀ a, net a xs = net a ys := by
  apply (same_direction_iff xs ys).mpr
  intro i
  specialize hx i
  specialize hy i
  omega

def gross (a : Mark) (xs : List Mark) : Nat :=
  xs.count a + xs.count (rev a)

/-- The same nonzero net can conceal different gross counts. -/
theorem gross_can_change :
    (∀ a, net a [0,0,5] = net a [0,1,4]) ∧
    net 0 [0,0,5] = 1 ∧ gross 0 [0,0,5] = 3 ∧ gross 0 [0,1,4] = 1 := by
  decide

end R2DATG.Direction
