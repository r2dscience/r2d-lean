/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Addendum 234. Physical realization is constrained by mathematical compatibility.

The symbols below are arbitrary mathematical types. The model treats the
protocol as an argument of the response. No physical outcome is postulated.
The only hypotheses about measurements occur in theorem statements.
-/

namespace R2D.A234

section Physical
variable {H X Y Z A : Type}

/-- A state actually attained at the cut. The attainable domain may be empty. -/
def Attained (r : H → X) := {x : X // ∃ h, r h = x}

def atCut (r : H → X) (h : H) : Attained r := ⟨r h, h, rfl⟩

/-- The rows of P are the complete responses to the specified protocols. -/
def Sufficient (P : H → Z → A) (r : H → X) : Prop :=
  ∀ h k, r h = r k → P h = P k

/-- A total decoder on the attained domain. -/
def Realizes (P : H → Z → A) (r : H → X) : Prop :=
  ∃ f : Attained r → Z → A, ∀ h z, f (atCut r h) z = P h z

theorem decoder_iff (P : H → Z → A) (r : H → X) :
    Realizes P r ↔ Sufficient P r := by
  constructor
  · rintro ⟨f,hf⟩ h k e
    have eq : atCut r h = atCut r k := Subtype.ext e
    funext z
    rw [← hf h z, ← hf k z, eq]
  · intro hs
    refine ⟨fun x => P (Classical.choose x.property), ?_⟩
    intro h z
    have e := Classical.choose_spec (atCut r h).property
    exact congrFun (hs _ h e) z

theorem profile_is_sufficient (P : H → Z → A) : Realizes P P :=
  (decoder_iff P P).mpr (fun _ _ e => e)

/-- The map from any sufficient state to the row is unique on attained states.
Physical carriers may differ even when their decoded responses agree. -/
theorem unique_row_map (P : H → Z → A) (r : H → X) (hs : Sufficient P r) :
    ∃ f : Attained r → Z → A, (∀ h, f (atCut r h) = P h) ∧
      ∀ g : Attained r → Z → A, (∀ h, g (atCut r h) = P h) → g = f := by
  obtain ⟨f,hf⟩ := (decoder_iff P r).mpr hs
  have rows : ∀ h, f (atCut r h) = P h := fun h => funext (hf h)
  refine ⟨f,rows,?_⟩
  intro g hg
  funext x
  obtain ⟨h,eq⟩ := x.property
  have e : atCut r h = x := Subtype.ext eq
  rw [← e, hg, rows]

/-- Treating the attained rows themselves as histories permits no second
merger for the same family of required answers. -/
theorem row_idempotence (P : H → Z → A) (r : Attained P → X) :
    Realizes (fun u : Attained P => u.val) r ↔
      ∀ u v : Attained P, r u = r v → u = v := by
  rw [decoder_iff]
  exact ⟨fun hs u v eq => Subtype.ext (hs u v eq),
    fun hs u v eq => congrArg Subtype.val (hs u v eq)⟩

/-- Applying any reproducible recoding cannot restore a missing distinction. -/
theorem recoding (P : H → Z → A) (r : H → X) (c : X → Y)
    (hs : Sufficient P (fun h => c (r h))) : Sufficient P r :=
  fun h k e => hs h k (congrArg c e)

theorem redundant_coordinate (P : H → Z → A) (r : H → X) (c : X → Y) :
    Sufficient P (fun h => (r h, c (r h))) ↔ Sufficient P r := by
  constructor
  · intro hs h k e
    exact hs h k (by simp only [e])
  · intro hs h k e
    exact hs h k (congrArg Prod.fst e)

/-- A difference under a common test forces a state difference. -/
theorem forced_distinction (P : H → Z → A) (r : H → X) (hs : Realizes P r)
    (h k : H) (z : Z) (diff : P h z ≠ P k z) : r h ≠ r k :=
  fun eq => diff (congrFun ((decoder_iff P r).mp hs h k eq) z)

/-- Matched preparations with different responses refute every deterministic
decoder based solely on their common measured occupancy and the common test. -/
theorem matched_preparations (P : H → Z → A) (occ : H → X)
    (h k : H) (z : Z) (matched : occ h = occ k) (diff : P h z ≠ P k z) :
    ¬ Realizes P occ ∧ ∀ c : X → Y, ¬ Realizes P (fun x => c (occ x)) := by
  constructor
  · exact fun model => forced_distinction P occ model h k z diff matched
  · intro c model
    exact forced_distinction P _ model h k z diff (congrArg c matched)

/-- When a joint state suffices, its extra component must separate the pair. -/
theorem additional_distinction (P : H → Z → A) (occ : H → X) (aux : H → Y)
    (hs : Realizes P (fun h => (occ h, aux h)))
    (h k : H) (z : Z) (matched : occ h = occ k) (diff : P h z ≠ P k z) :
    aux h ≠ aux k :=
  fun eq => forced_distinction P _ hs h k z diff (Prod.ext matched eq)

/-- Scaled integer observations with independently specified nonnegative
radii admit a common prediction exactly when their closed intervals meet. -/
theorem common_prediction_iff (a b : Int) (e f : Nat) :
    (∃ x : Int, (a - x).natAbs ≤ e ∧ (b - x).natAbs ≤ f) ↔
      (a - b).natAbs ≤ e + f := by
  constructor
  · rintro ⟨x,ha,hb⟩
    omega
  · intro ok
    by_cases h : a - (e : Int) ≤ b - (f : Int)
    · exact ⟨b - (f : Int), by omega, by omega⟩
    · exact ⟨a - (e : Int), by omega, by omega⟩

/-- A deterministic predictor must have errors whose radii cover the gap
between matched observations. No noise distribution is assumed. -/
theorem matched_error_bound (obs : H → Z → Int) (occ : H → X)
    (predict : X → Z → Int) (h k : H) (z : Z) (e f : Nat)
    (matched : occ h = occ k)
    (ha : (obs h z - predict (occ h) z).natAbs ≤ e)
    (hb : (obs k z - predict (occ k) z).natAbs ≤ f) :
    (obs h z - obs k z).natAbs ≤ e + f := by
  rw [matched] at ha
  exact (common_prediction_iff _ _ e f).mp ⟨predict (occ k) z, ha, hb⟩

/-- A sensitivity bound on predicted responses extends the exact match.
L and d are scaled so that L*d has the same units as the two predictions. -/
theorem near_match (a b u v : Int) (e f L d : Nat)
    (ha : (a-u).natAbs ≤ e) (hb : (b-v).natAbs ≤ f)
    (sensitivity : (u-v).natAbs ≤ L*d) :
    (a-b).natAbs ≤ e + f + L*d := by omega

end Physical

section Capacity

/-- Finite pigeonhole bound by deleting one code at a time.
Adapted from the code-list argument in Addendum 232. -/
theorem finite_codes {D : Nat} (xs : List Nat) (code : Fin D → Nat)
    (mem : ∀ i, code i ∈ xs) (sep : ∀ i j, code i = code j → i = j) :
    D ≤ xs.length := by
  induction D generalizing xs with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    let last : Fin (D+1) := ⟨D, by omega⟩
    let lift : Fin D → Fin (D+1) := fun i => ⟨i.val, by omega⟩
    have avail : ∀ i, code (lift i) ∈ xs.erase (code last) := by
      intro i
      have ne : code (lift i) ≠ code last := by
        intro eq
        have e : i.val = D := congrArg Fin.val (sep _ _ eq)
        omega
      exact (List.mem_erase_of_ne ne).mpr (mem _)
    have bound := ih _ (fun i => code (lift i)) avail
      (fun _ _ e => Fin.ext (congrArg (fun i : Fin (D+1) => i.val) (sep _ _ e)))
    rw [List.length_erase_of_mem (mem last)] at bound
    have := List.length_pos_of_mem (mem last)
    omega

/-- Exact capacity when every assignment to K distinct states is permitted.
The index d numbers the D different rows, without counting duplicate histories. -/
theorem finite_capacity {H Z A : Type} (P : H → Z → A) {D : Nat}
    (d : H → Fin D) (onto : ∀ i, ∃ h, d h = i)
    (rows : ∀ h k, d h = d k ↔ P h = P k) (K : Nat) :
    (∃ r : H → Fin K, Realizes P r) ↔ D ≤ K := by
  constructor
  · rintro ⟨r,model⟩
    have hs := (decoder_iff P r).mp model
    let rep := fun i => Classical.choose (onto i)
    have hr : ∀ i, d (rep i) = i := fun i => Classical.choose_spec (onto i)
    have sep : ∀ i j, (r (rep i)).val = (r (rep j)).val → i = j := by
      intro i j eq
      have same := (rows _ _).mpr (hs _ _ (Fin.ext eq))
      rwa [hr,hr] at same
    simpa using finite_codes (List.range K) (fun i => (r (rep i)).val)
      (fun i => List.mem_range.mpr (r (rep i)).isLt) sep
  · intro fits
    refine ⟨fun h => ⟨(d h).val, Nat.lt_of_lt_of_le (d h).isLt fits⟩, ?_⟩
    apply (decoder_iff _ _).mpr
    intro h k eq
    exact (rows h k).mp (Fin.ext (congrArg (fun j : Fin K => j.val) eq))
end Capacity

namespace Three

/-! Three positions. 0, 1, 2, 3 in the second component represent
000, 110, 011, 101 in that order. On these four patterns, binary exclusive
OR of the two-bit indices is the same as componentwise parity addition. -/
abbrev Turn := Fin 3
abbrev Pairs := Fin 4
abbrev Joint := Turn × Pairs

def paritySum (a b : Pairs) : Pairs :=
  ⟨Nat.xor a.val b.val % 4, Nat.mod_lt _ (by decide)⟩

def rotateParity (v : Pairs) : Pairs :=
  if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else 1

def bits (v : Pairs) : Bool × Bool × Bool :=
  if v = 0 then (false,false,false)
  else if v = 1 then (true,true,false)
  else if v = 2 then (false,true,true)
  else (true,false,true)

theorem parity_bits : ∀ a b : Pairs, bits (paritySum a b) =
    ((bits a).1 ^^ (bits b).1, (bits a).2.1 ^^ (bits b).2.1,
      (bits a).2.2 ^^ (bits b).2.2) := by decide

theorem rotate_bits : ∀ v : Pairs, bits (rotateParity v) =
    ((bits v).2.2, (bits v).1, (bits v).2.1) := by decide

def join (x y : Joint) : Joint := (x.1 + y.1, paritySum x.2 y.2)

def rotate (x : Joint) : Joint := (x.1,rotateParity x.2)

def reverseTurn (d : Turn) : Turn := d + d

def opposite (x : Joint) : Joint := (reverseTurn x.1,x.2)

theorem join_self_opposite (x : Joint) : join x (opposite x) = (0,0) := by
  exact Prod.ext ((by decide : ∀ d : Turn, d + reverseTurn d = 0) x.1)
    ((by decide : ∀ v : Pairs, paritySum v v = 0) x.2)

theorem join_comm (x y : Joint) : join x y = join y x := by
  exact Prod.ext ((by decide : ∀ d e : Turn, d + e = e + d) x.1 y.1)
    ((by decide : ∀ v w : Pairs, paritySum v w = paritySum w v) x.2 y.2)

theorem join_assoc (x y z : Joint) : join (join x y) z = join x (join y z) := by
  exact Prod.ext ((by decide : ∀ a b c : Turn, a + b + c = a + (b + c)) x.1 y.1 z.1)
    ((by decide : ∀ a b c : Pairs, paritySum (paritySum a b) c =
      paritySum a (paritySum b c)) x.2 y.2 z.2)

theorem rotate_join (x y : Joint) : rotate (join x y) = join (rotate x) (rotate y) := by
  exact Prod.ext rfl
    ((by decide : ∀ a b : Pairs, rotateParity (paritySum a b) =
      paritySum (rotateParity a) (rotateParity b)) x.2 y.2)

/-- An elementary pass is blank, or one transfer on any pair in either direction.
Direction 1 adds a clockwise step and 2 a counterclockwise step. -/
def basic (x : Joint) : Prop := (x.1 = 0 ↔ x.2 = 0)

/-- Every joint record is realized by at most two elementary passes. -/
theorem two_passes (x : Joint) : ∃ y z : Joint, basic y ∧ basic z ∧ join y z = x := by
  obtain ⟨d,v⟩ := x
  let left : Joint := (if d = 1 then 2 else 1, if v = 1 then 2 else 1)
  let right : Joint := (d + reverseTurn left.1,paritySum v left.2)
  refine ⟨left,right,?_⟩
  dsimp [basic,join,left,right]
  revert d v
  decide

/-- Repeated transfer from position zero to position one. -/
def transfers : Nat → Joint
  | 0 => (0,0)
  | n + 1 => join (transfers n) (1,1)

theorem six_periodic (n : Nat) : transfers (n+6) = transfers n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.succ_add, transfers, ih, transfers]

theorem repeated_closure (n : Nat) :
    ((transfers n).1 = 0 ↔ n % 3 = 0) ∧
    ((transfers n).2 = 0 ↔ n % 2 = 0) ∧
    (transfers n = (0,0) ↔ n % 6 = 0) := by
  have small : ∀ i : Fin 6,
      ((transfers i.val).1 = 0 ↔ i.val % 3 = 0) ∧
      ((transfers i.val).2 = 0 ↔ i.val % 2 = 0) ∧
      (transfers i.val = (0,0) ↔ i.val % 6 = 0) := by decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 6
    · exact small ⟨n,h⟩
    · have p : transfers n = transfers (n-6) := by
        exact (congrArg transfers (show n = n-6+6 by omega)).trans (six_periodic (n-6))
      rw [p]
      have a := ih (n-6) (by omega)
      rwa [show (n-6)%3=n%3 by omega, show (n-6)%2=n%2 by omega,
        show (n-6)%6=n%6 by omega] at a

def turnCloses (x y : Joint) : Bool := decide (x.1 + y.1 = 0)
def pairsClose (x y : Joint) : Bool := decide (paritySum x.2 y.2 = 0)
def bothClose (x y : Joint) : Bool := turnCloses x y && pairsClose x y

theorem turn_iff (x y : Joint) : turnCloses x y = true ↔ y.1 = reverseTurn x.1 := by
  exact (by decide : ∀ a b : Turn, decide (a + b = 0) = true ↔ b = reverseTurn a) x.1 y.1

theorem pairs_iff (x y : Joint) : pairsClose x y = true ↔ y.2 = x.2 := by
  exact (by decide : ∀ a b : Pairs, decide (paritySum a b = 0) = true ↔ b = a) x.2 y.2

theorem both_iff (x y : Joint) : bothClose x y = true ↔ y = opposite x := by
  simp only [bothClose,Bool.and_eq_true,turn_iff,pairs_iff]
  constructor
  · exact fun h => Prod.ext h.1 h.2
  · intro h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    exact ⟨a,b⟩

def canContinue (x : Joint) (_ : Unit) : Prop := ∃ y, bothClose x y = true

theorem can_always_continue (x : Joint) : canContinue x () :=
  ⟨opposite x, (both_iff _ _).mpr rfl⟩

theorem turn_rows (x y : Joint) : x.1 = y.1 ↔ turnCloses x = turnCloses y := by
  constructor
  · intro h
    funext z
    simp only [turnCloses,h]
  · intro h
    have hx : turnCloses x (opposite x) = true := (turn_iff _ _).mpr rfl
    rw [h, turn_iff] at hx
    exact (by decide : ∀ a b : Turn, reverseTurn a = reverseTurn b → a = b) x.1 y.1 hx

theorem pairs_rows (x y : Joint) : x.2 = y.2 ↔ pairsClose x = pairsClose y := by
  constructor
  · intro h
    funext z
    simp only [pairsClose,h]
  · intro h
    have hx : pairsClose x (opposite x) = true := (pairs_iff _ _).mpr rfl
    rw [h, pairs_iff] at hx
    exact hx

theorem both_rows (x y : Joint) : x = y ↔ bothClose x = bothClose y := by
  constructor
  · exact congrArg bothClose
  · intro h
    have hx : bothClose x (opposite x) = true := (both_iff _ _).mpr rfl
    rw [h,both_iff] at hx
    apply Prod.ext
    · have e := congrArg Prod.fst hx
      exact (by decide : ∀ a b : Turn, reverseTurn a = reverseTurn b → a = b) x.1 y.1 e
    · have e := congrArg Prod.snd hx
      exact e

def pack (x : Joint) : Fin 12 := ⟨3*x.2.val+x.1.val,by omega⟩

theorem pack_onto (i : Fin 12) : ∃ x, pack x = i := by
  refine ⟨(⟨i.val % 3,by omega⟩,⟨i.val / 3,by omega⟩),?_⟩
  apply Fin.ext
  simp only [pack]
  omega

theorem pack_iff (x y : Joint) : pack x = pack y ↔ x = y := by
  constructor
  · intro e
    have eq := congrArg Fin.val e
    simp only [pack] at eq
    apply Prod.ext <;> apply Fin.ext <;> omega
  · exact congrArg pack

theorem existence_minimum (K : Nat) :
    (∃ r : Joint → Fin K, Realizes canContinue r) ↔ 1 ≤ K := by
  apply finite_capacity canContinue (fun _ => (0 : Fin 1)) _ _ K
  · intro i
    exact ⟨(0,0),Fin.ext (by omega)⟩
  · intro x y
    constructor
    · intro _
      funext z
      exact propext ⟨fun _ => can_always_continue y,fun _ => can_always_continue x⟩
    · intro _
      rfl

theorem displacement_minimum (K : Nat) :
    (∃ r : Joint → Fin K, Realizes turnCloses r) ↔ 3 ≤ K :=
  finite_capacity turnCloses Prod.fst (fun i => ⟨(i,0),rfl⟩) turn_rows K

theorem parity_minimum (K : Nat) :
    (∃ r : Joint → Fin K, Realizes pairsClose r) ↔ 4 ≤ K :=
  finite_capacity pairsClose Prod.snd (fun i => ⟨(0,i),rfl⟩) pairs_rows K

theorem joint_minimum (K : Nat) :
    (∃ r : Joint → Fin K, Realizes bothClose r) ↔ 12 ≤ K :=
  finite_capacity bothClose pack pack_onto
    (fun x y => (pack_iff x y).trans (both_rows x y)) K

section Reductions
variable {R : Type}

/-- Equality must survive every common passage and every common change
of origin. A coarser question can discard the original closing condition. -/
def Stable (r : Joint → R) : Prop :=
  (∀ x y t, r x = r y → r (join x t) = r (join y t)) ∧
  (∀ x y, r x = r y → r (rotate x) = r (rotate y))

theorem join_eq {r : Joint → R} (st : Stable r)
    {a b c d : Joint} (hab : r a = r b) (hcd : r c = r d) :
    r (join a c) = r (join b d) := by
  have h := st.1 _ _ b hcd
  rw [join_comm c b, join_comm d b] at h
  exact (st.1 _ _ c hab).trans h

theorem four_copies (x : Joint) :
    join (join x x) (join x x) = (x.1,0) := by
  exact Prod.ext ((by decide : ∀ a : Turn, a+a+(a+a)=a) x.1)
    ((by decide : ∀ v : Pairs, paritySum (paritySum v v) (paritySum v v)=0) x.2)

theorem three_copies (x : Joint) :
    join (join x x) x = (0,x.2) := by
  exact Prod.ext ((by decide : ∀ a : Turn, a+a+a=0) x.1)
    ((by decide : ∀ v : Pairs, paritySum (paritySum v v) v=v) x.2)

theorem parts_join (a : Turn) (v : Pairs) : join (a,0) (0,v) = (a,v) :=
  Prod.ext ((by decide : ∀ d : Turn, d + 0 = d) a)
    ((by decide : ∀ w : Pairs, paritySum 0 w = w) v)

theorem stable_split {r : Joint → R} (st : Stable r) (x y : Joint) :
    r x = r y ↔ r (x.1,0) = r (y.1,0) ∧ r (0,x.2) = r (0,y.2) := by
  constructor
  · intro eq
    have twice := join_eq st eq eq
    have four := join_eq st twice twice
    have three := join_eq st twice eq
    rw [four_copies,four_copies] at four
    rw [three_copies,three_copies] at three
    exact ⟨four,three⟩
  · rintro ⟨fst,snd⟩
    have h := join_eq st fst snd
    rw [parts_join,parts_join] at h
    exact h

/-- A distinction that survives addition on three positions either
determines displacement exactly or distinguishes none of the three. -/
theorem turn_irreducible (f : Turn → R)
    (add : ∀ a b t, f a = f b → f (a+t) = f (b+t)) :
    (∀ a, f a = f 0) ∨ (∀ a b, f a = f b → a = b) := by
  classical
  by_cases h : ∀ a b, f a = f b → a = b
  · exact Or.inr h
  left
  have hit : ∃ a b, f a = f b ∧ a ≠ b := by
    apply Classical.byContradiction
    intro none
    exact h (fun a b e => Classical.byContradiction (fun ne => none ⟨a,b,e,ne⟩))
  obtain ⟨a,b,e,ne⟩ := hit
  let t := a + reverseTurn b
  have nz : t ≠ 0 := (by decide : ∀ i j : Turn, i ≠ j → i + reverseTurn j ≠ 0) a b ne
  have h1 := add a b (reverseTurn b) e
  rw [(by decide : ∀ i : Turn, i + reverseTurn i = 0) b] at h1
  have ht : f t = f 0 := h1
  have h2 := add t 0 t ht
  rw [(by decide : ∀ i : Turn, 0 + i = i) t] at h2
  intro x
  rcases (by decide : ∀ i j : Turn, i ≠ 0 → j = 0 ∨ j = i ∨ j = i+i) t x nz
    with h0 | hone | htwo
  · rw [h0]
  · rw [hone,ht]
  · rw [htwo,h2,ht]

/-- Three nonzero parity patterns make up one rotation orbit. Identifying
two different records forces all four to have the same answer. -/
theorem parity_irreducible (f : Pairs → R)
    (add : ∀ a b t, f a = f b → f (paritySum a t) = f (paritySum b t))
    (rot : ∀ a b, f a = f b → f (rotateParity a) = f (rotateParity b)) :
    (∀ a, f a = f 0) ∨ (∀ a b, f a = f b → a = b) := by
  classical
  by_cases h : ∀ a b, f a = f b → a = b
  · exact Or.inr h
  left
  have hit : ∃ a b, f a = f b ∧ a ≠ b := by
    apply Classical.byContradiction
    intro none
    exact h (fun a b e => Classical.byContradiction (fun ne => none ⟨a,b,e,ne⟩))
  obtain ⟨a,b,e,ne⟩ := hit
  let t := paritySum a b
  have nz : t ≠ 0 := (by decide : ∀ i j : Pairs, i ≠ j → paritySum i j ≠ 0) a b ne
  have h1 := add a b b e
  rw [(by decide : ∀ i : Pairs, paritySum i i = 0) b] at h1
  have ht : f t = f 0 := h1
  have hr : f (rotateParity t) = f 0 := rot t 0 ht
  have hrr : f (rotateParity (rotateParity t)) = f 0 := rot _ 0 hr
  intro x
  rcases (by decide : ∀ i j : Pairs, i ≠ 0 → j = 0 ∨ j = i ∨
      j = rotateParity i ∨ j = rotateParity (rotateParity i)) t x nz
    with h0 | hone | htwo | hthree
  · rw [h0]
  · rw [hone,ht]
  · rw [htwo,hr]
  · rw [hthree,hrr]

/-- The complete classification up to names of output states. -/
theorem four_classifications {r : Joint → R} (st : Stable r) :
    (∀ x y, r x = r y) ∨
    (∀ x y, r x = r y ↔ x.1 = y.1) ∨
    (∀ x y, r x = r y ↔ x.2 = y.2) ∨
    (∀ x y, r x = r y ↔ x = y) := by
  have h₁ := turn_irreducible (fun a => r (a,0)) (fun a b t e => by
    simpa only [join, (by decide : paritySum 0 0 = 0)] using st.1 (a,0) (b,0) (t,0) e)
  have h₂ := parity_irreducible (fun a => r (0,a))
    (fun a b t e => st.1 _ _ (0,t) e) (fun a b e => st.2 _ _ e)
  rcases h₁ with same₁ | inj₁ <;> rcases h₂ with same₂ | inj₂
  · left
    intro x y
    exact (stable_split st x y).mpr
      ⟨(same₁ _).trans (same₁ _).symm,(same₂ _).trans (same₂ _).symm⟩
  · right; right; left
    intro x y
    rw [stable_split st x y]
    exact ⟨fun h => inj₂ _ _ h.2,
      fun h => ⟨(same₁ _).trans (same₁ _).symm,congrArg (fun v => r (0,v)) h⟩⟩
  · right; left
    intro x y
    rw [stable_split st x y]
    exact ⟨fun h => inj₁ _ _ h.1,
      fun h => ⟨congrArg (fun d => r (d,0)) h,(same₂ _).trans (same₂ _).symm⟩⟩
  · right; right; right
    intro x y
    constructor
    · intro h
      obtain ⟨a,b⟩ := (stable_split st x y).mp h
      exact Prod.ext (inj₁ _ _ a) (inj₂ _ _ b)
    · exact congrArg r

theorem stable_examples :
    Stable (fun _ : Joint => ()) ∧ Stable (fun x : Joint => x.1) ∧
    Stable (fun x : Joint => x.2) ∧ Stable (fun x : Joint => x) := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ t e => congrArg (fun d => d + t.1) e,fun _ _ e => e⟩
  · exact ⟨fun _ _ t e => congrArg (fun v => paritySum v t.2) e,
        fun _ _ e => congrArg rotateParity e⟩
  · exact ⟨fun _ _ t e => congrArg (fun x => join x t) e, fun _ _ e => congrArg rotate e⟩

/-- Any answer recoverable from either projection separately is constant. -/
theorem common_constant (r : Joint → R) (f : Turn → R) (g : Pairs → R)
    (hf : ∀ x, r x = f x.1) (hg : ∀ x, r x = g x.2) (x y : Joint) : r x = r y := by
  calc
    r x = f x.1 := hf x
    _ = r (x.1,y.2) := (hf (x.1,y.2)).symm
    _ = g y.2 := hg (x.1,y.2)
    _ = r y := (hg y).symm

end Reductions
end Three
end R2D.A234
