/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 243 · Primitive cycles and the positive spectrum

Use the integral coefficients of the logarithmic derivative in the first
variable. In the rooted word sum, mark one of the first passage's x-units.
A primitive cycle of bidegree (u,v), repeated d times, contributes u marks
in total over all distinct starts. This is (du)/d without fractions.

Two inputs to the final comparison are explicit. A list permutation certifies
the enumeration of rooted words by cyclic classes. A coefficient identity
records the external denominator formula in Kang–Kim (4.9). Neither input
assumes that the number of primitive cycles is W(mn).
-/

namespace R2D243.Cycles

abbrev Table := Nat → Nat → Nat

/-- The shifted indices make both increments positive.
The passage (i+1,j+1) has W(i+j+1) available labels. -/
structure Passage (W : Nat → Nat) where
  i : Nat
  j : Nat
  label : Fin (W (i + j + 1))

abbrev Word (W : Nat → Nat) := List (Passage W)
abbrev Catalogue (W : Nat → Nat) := Nat → Nat → List (Word W)

variable {W : Nat → Nat}

/-- A word has as many possible marks as x-units on its first passage. -/
def marks : Word W → Nat
  | [] => 0
  | p :: _ => p.i + 1

def xDegree (w : Word W) : Nat := (w.map (fun p => p.i + 1)).sum

def yDegree (w : Word W) : Nat := (w.map (fun p => p.j + 1)).sum

def weight (ws : List (Word W)) : Nat := (ws.map marks).sum

theorem weight_append (u v : List (Word W)) :
    weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih =>
    change marks a + weight (u ++ v) = marks a + weight u + weight v
    rw [ih, Nat.add_assoc]

theorem weight_perm {u v : List (Word W)} (p : List.Perm u v) :
    weight u = weight v := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (marks a + ·) ih
  | swap a b l =>
    change marks b + (marks a + weight l) = marks a + (marks b + weight l)
    omega
  | trans _ _ h k => exact h.trans k

/-- All starts, visiting each position once. The first argument stores
the part of the word already visited. -/
def starts (seen : Word W) : Word W → List (Word W)
  | [] => []
  | p :: tail => (p :: (tail ++ seen)) :: starts (seen ++ [p]) tail

def copies (d : Nat) (w : Word W) : Word W :=
  match d with
  | 0 => []
  | r+1 => w ++ copies r w

theorem copies_length (d : Nat) (w : Word W) :
    (copies d w).length = d * w.length := by
  induction d with
  | zero => simp [copies]
  | succ r ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_injective {d : Nat} (hd : 0 < d) {u v : Word W}
    (h : copies d u = copies d v) : u = v := by
  have eq := congrArg List.length h
  rw [copies_length, copies_length] at eq
  have el := Nat.eq_of_mul_eq_mul_left hd eq
  cases d with
  | zero => omega
  | succ r =>
    have e := congrArg (List.take u.length) h
    simp only [copies, List.take_left] at e
    rw [el, List.take_left] at e
    exact e

theorem starts_length (a w : Word W) : (starts a w).length = w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons p w ih => simp [starts, ih]

/-- Primitive means no two choices of starting position coincide. -/
def Primitive (w : Word W) : Prop := w ≠ [] ∧ (starts [] w).Nodup

def rooted (d : Nat) (w : Word W) : List (Word W) :=
  (starts [] w).map (copies d)

/-- Repetition of a primitive cycle preserves its distinct starts. -/
theorem copies_preserve_nodup {d : Nat} (hd : 0 < d) (ws : List (Word W))
    (h : ws.Nodup) : (ws.map (copies d)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact hn (copies_injective hd he ▸ hv)

theorem repeated_distinct_starts {d : Nat} (hd : 0 < d) {w : Word W}
    (h : Primitive w) :
    (rooted d w).Nodup ∧ (rooted d w).length = w.length := by
  exact ⟨copies_preserve_nodup hd _ h.2, by simp [rooted, starts_length]⟩


/-- Move the starting position across a repeated block. -/
theorem copies_rotate (r : Nat) (p q : Word W) :
    copies r (p ++ q) ++ p = p ++ copies r (q ++ p) := by
  induction r with
  | zero => simp [copies]
  | succ r ih => simp only [copies, List.append_assoc, ih]

theorem copies_add (r s : Nat) (w : Word W) :
    copies (r+s) w = copies r w ++ copies s w := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [Nat.succ_add, copies, copies, ih, List.append_assoc]

/-- Factor out the starting positions inside a single copy of a word. -/
theorem starts_chunk (a p q b : Word W) (r : Nat) (e : b ++ a = copies r (p ++ q)) :
    starts (a ++ p) (q ++ b) =
      (starts p q).map (copies (r+1)) ++ starts (a ++ (p ++ q)) b := by
  induction q generalizing p with
  | nil => simp [starts]
  | cons c q ih =>
    have he : b ++ a = copies r ((p ++ [c]) ++ q) := by simpa using e
    have tail := ih (p ++ [c]) he
    have head : c :: ((q ++ b) ++ (a ++ p)) = copies (r+1) (c :: (q ++ p)) := by
      have e' := congrArg (· ++ p) e
      dsimp only at e'
      rw [copies_rotate] at e'
      have k : b ++ (a ++ p) = p ++ copies r (c :: (q ++ p)) := by
        simpa [List.append_assoc] using e'
      simp [copies, List.append_assoc, k]
    rw [List.cons_append, starts, starts, List.map_cons, List.cons_append, head]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at tail ⊢
    exact congrArg (List.cons _) tail

theorem starts_block (w : Word W) (a b : Nat) :
    starts (copies a w) (copies (b+1) w) =
      rooted (a+b+1) w ++ starts (copies (a+1) w) (copies b w) := by
  have h : copies b w ++ copies a w = copies (a+b) ([] ++ w) := by
    rw [Nat.add_comm, copies_add, List.nil_append]
  have s := starts_chunk (copies a w) [] w (copies b w) (a+b) h
  have he : copies a w ++ w = w ++ copies a w := by
    simpa using copies_rotate a w []
  simp only [List.append_nil, List.nil_append, he] at s
  exact s

theorem starts_blocks_mem (w t : Word W) (a b : Nat) :
    t ∈ starts (copies a w) (copies (b+1) w) ↔ t ∈ rooted (a+b+1) w := by
  induction b generalizing a with
  | zero => rw [starts_block]; simp [copies, starts]
  | succ b ih =>
    rw [starts_block, List.mem_append, ih]
    rw [show a + 1 + b + 1 = a + b.succ + 1 by omega, or_self]

/-- Every start of the repeated word is accounted for. The distinctness
lemma proves that the list on the right has no duplicates when w is primitive. -/
theorem starts_copies_mem {d : Nat} (hd : 0 < d) (w t : Word W) :
    t ∈ starts [] (copies d w) ↔ t ∈ rooted d w := by
  cases d with
  | zero => omega
  | succ r => simpa [copies] using starts_blocks_mem w t 0 r

/-- A repeated block with two or more copies fails the distinct-start test. -/
theorem proper_power_not_primitive (w : Word W) {d : Nat} (hd : 1 < d) :
    ¬ Primitive (copies d w) := by
  intro h
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero => omega
    | succ r =>
      cases w with
      | nil =>
        have z := copies_length (W := W) (r+2) []
        exact h.1 (List.length_eq_zero_iff.mp (by simpa using z))
      | cons a w =>
        have startsEq := starts_block (a :: w) 0 (r+1)
        rw [Nat.zero_add] at startsEq
        have nd := h.2
        change (starts (copies 0 (a :: w)) (copies (r+1+1) (a :: w))).Nodup at nd
        rw [startsEq] at nd
        have hblock := starts_block (a :: w) (0+1) r
        rw [show 0+1+r+1 = r+1+1 by omega] at hblock
        rw [hblock] at nd
        unfold rooted at nd
        simp only [starts, List.map_cons, List.cons_append] at nd
        have z := (List.nodup_cons.mp nd).1
        exact z (List.mem_append.mpr (Or.inr (List.mem_cons_self)))

theorem primitive_copies_iff (w : Word W) {d : Nat} (hd : 0 < d) :
    Primitive (copies d w) ↔ d = 1 ∧ Primitive w := by
  by_cases e : d = 1
  · subst d
    simp [copies]
  · exact iff_of_false (proper_power_not_primitive w (by omega)) (fun h => e h.1)

/-- Euclidean cancellation for commuting words. -/
theorem commuting_blocks (p q : Word W) (e : p ++ q = q ++ p) :
    ∃ (z : Word W) (a b : Nat), p = copies a z ∧ q = copies b z := by
  induction n : p.length + q.length using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    by_cases ep : p = []
    · exact ⟨q,0,1,ep,by simp [copies]⟩
    by_cases eq : q = []
    · exact ⟨p,1,0,by simp [copies],eq⟩
    have hp := List.length_pos_iff.mpr ep
    have hq := List.length_pos_iff.mpr eq
    rcases List.append_eq_append_iff.mp e with ⟨r,h,k⟩ | ⟨r,h,k⟩
    · subst q
      rw [List.length_append] at n
      obtain ⟨z,a,b,f,g⟩ := ih (p.length+r.length) (by omega) p r k rfl
      exact ⟨z,a,a+b,f,by rw [copies_add, ← f, ← g]⟩
    · subst p
      rw [List.length_append] at n
      obtain ⟨z,a,b,f,g⟩ := ih (q.length+r.length) (by omega) q r k rfl
      exact ⟨z,a+b,a,by rw [copies_add, ← f, ← g],f⟩

theorem rotation_split (a w t : Word W) :
    t ∈ starts a w ↔ ∃ p q, w = p ++ q ∧ q ≠ [] ∧ t = q ++ a ++ p := by
  induction w generalizing a with
  | nil => simp [starts]
  | cons x xs ih =>
    rw [starts, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨p,q,h,k,rfl⟩)
      · exact ⟨[],x :: xs,by simp,by simp,by simp⟩
      · exact ⟨x :: p,q,by simp [h],k,by simp [List.append_assoc]⟩
    · rintro ⟨p,q,h,k,rfl⟩
      cases p with
      | nil => left; rw [List.nil_append] at h; simp [← h]
      | cons b bs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact Or.inr ⟨bs,q,rfl,k,by simp [List.append_assoc]⟩

theorem unpowered_starts (w a : Word W)
    (hyp : ∀ (z : Word W) (d : Nat), 1 < d → a ++ w ≠ copies d z) :
    (starts a w).Nodup := by
  induction w generalizing a with
  | nil => simp [starts]
  | cons b bs ih =>
    rw [starts, List.nodup_cons]
    refine ⟨?_, ih (a++[b]) (by simpa using hyp)⟩
    intro he
    obtain ⟨p,q,h,k,e⟩ := (rotation_split _ _ _).mp he
    subst bs
    have hc : (b::p) ++ (q ++ a) = (q ++ a) ++ (b::p) := by
      simpa [List.append_assoc] using e
    obtain ⟨z,i,j,g,r⟩ := commuting_blocks _ _ hc
    have hi : i ≠ 0 := by intro h; simp [h,copies] at g
    have hj : j ≠ 0 := by intro h; simp [h,copies,k] at r
    have hlen : 1 < i+j := by omega
    have rot : (b::(p++q)) ++ a = copies (i+j) z := by
      rw [copies_add, ← g, ← r]; simp
    by_cases ha : a = []
    · apply hyp z (i+j) hlen
      simpa [ha] using rot
    have mem : a ++ (b::(p++q)) ∈ starts [] (copies (i+j) z) := by
      rw [← rot, rotation_split]
      exact ⟨b::(p++q), a,rfl,ha,by simp⟩
    rw [starts_copies_mem (by omega : 0 < i+j), rooted, List.mem_map] at mem
    obtain ⟨y,_,hy⟩ := mem
    exact hyp y (i+j) hlen hy.symm

/-- The distinct-start criterion is exactly non-repetition for nonempty words. -/
theorem primitive_iff_no_power {w : Word W} (hw : w ≠ []) :
    Primitive w ↔ ∀ (z : Word W) (d : Nat), 1 < d → w ≠ copies d z := by
  constructor
  · intro e z d hd hf
    subst w
    exact proper_power_not_primitive z hd e
  · intro h
    exact ⟨hw,unpowered_starts w [] h⟩

theorem marked_starts (r : Nat) (a w : Word W) :
    weight ((starts a w).map (copies (r+1))) = xDegree w := by
  induction w generalizing a with
  | nil => rfl
  | cons p w ih =>
    change (p.i + 1) + weight ((starts (a ++ [p]) w).map (copies (r+1))) =
      (p.i+1) + xDegree w
    rw [ih]

/-- All starts together contribute exactly the first degree of the
primitive word, independently of the number of repetitions. -/
theorem rooted_weight {d : Nat} (hd : 0 < d) (w : Word W) :
    weight (rooted d w) = xDegree w := by
  cases d with
  | zero => omega
  | succ r => exact marked_starts r [] w


/-- Select the primitive cycles that can occur with repetition d. -/
def block (cycles : Catalogue W) (m n d : Nat) : List (Word W) :=
  if d ∣ m ∧ d ∣ n then
    (cycles (m/d) (n/d)).flatMap (rooted d)
  else []

def assembled (cycles : Catalogue W) (m n : Nat) : List (Word W) :=
  block cycles m n 1 ++ (List.range (m-1)).flatMap
    (fun r => block cycles m n (r+2))

/-- An enumeration certificate. The permutation requires equality of the
actual labeled words, with multiplicities, not just equality of totals.
The index m bounds the repetition because all x-increments are positive. -/
structure OrbitCatalogue (words cycles : Catalogue W) : Prop where
  graded : ∀ m n, 0 < m → 0 < n → ∀ w ∈ cycles m n,
    xDegree w = m ∧ yDegree w = n ∧ Primitive w
  unique : ∀ m n, 0 < m → 0 < n → (words m n).Nodup
  exhaustive : ∀ m n, 0 < m → 0 < n → ∀ w : Word W,
    w ∈ words m n ↔ xDegree w = m ∧ yDegree w = n
  grouping : ∀ m n, 0 < m → 0 < n → List.Perm (words m n) (assembled cycles m n)

def count (c : Catalogue W) : Table := fun m n => (c m n).length

/-- The factor (1 - x^u y^v)^e contributes u*e at (du,dv)
to the negative x-logarithmic derivative, after multiplying by x. -/
def contribution (E : Table) (m n d : Nat) : Nat :=
  if d ∣ m ∧ d ∣ n then (m/d) * E (m/d) (n/d) else 0

def lower (E : Table) (m n : Nat) : Nat :=
  ((List.range (m-1)).map (fun r => contribution E m n (r+2))).sum

def logCoeff (E : Table) (m n : Nat) : Nat := m * E m n + lower E m n

/-- External input. The left side is the coefficient of x A_x/(1-A):
a nonempty rooted word, marked on its first passage. The right side
uses only the supplied positive coefficients W, with arguments u*v.
No primitive-cycle count occurs in this hypothesis. -/
def DenominatorCoefficients (words : Catalogue W) : Prop :=
  ∀ m n, 0 < m → 0 < n →
    weight (words m n) = logCoeff (fun u v => W (u*v)) m n

theorem packet_weight {d m : Nat} (hd : 0 < d) (ws : List (Word W))
    (h : ∀ w ∈ ws, xDegree w = m) :
    weight (ws.flatMap (rooted d)) = m * ws.length := by
  induction ws with
  | nil => simp [weight]
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht : ∀ v ∈ ws, xDegree v = m := fun v hv =>
      h v (List.mem_cons_of_mem w hv)
    rw [List.flatMap_cons, weight_append, rooted_weight hd, ih ht, hw,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem block_weight {words cycles : Catalogue W} (h : OrbitCatalogue words cycles)
    {m n d : Nat} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d) :
    weight (block cycles m n d) = contribution (count cycles) m n d := by
  unfold block contribution
  by_cases e : d ∣ m ∧ d ∣ n
  · rw [if_pos e, if_pos e]
    apply packet_weight hd
    have hu := Nat.div_pos (Nat.le_of_dvd hm e.1) hd
    have hv := Nat.div_pos (Nat.le_of_dvd hn e.2) hd
    exact fun w hw => (h.graded _ _ hu hv w hw).1
  · rw [if_neg e, if_neg e]
    rfl

theorem weighted_flatMap (f : Nat → List (Word W)) (ds : List Nat) :
    weight (ds.flatMap f) = (ds.map (fun r => weight (f r))).sum := by
  induction ds with
  | nil => rfl
  | cons r ds ih => rw [List.flatMap_cons, weight_append, ih, List.map_cons, List.sum_cons]

/-- The coefficient form of the cycle product in (243.3). -/
theorem cycle_log_coefficient {words cycles : Catalogue W}
    (h : OrbitCatalogue words cycles) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    weight (words m n) = logCoeff (count cycles) m n := by
  rw [weight_perm (h.grouping m n hm hn), assembled, weight_append,
    block_weight h hm hn (by decide : 0 < 1), weighted_flatMap, logCoeff, lower]
  congr 1
  · simp [contribution]
  · apply congrArg List.sum
    exact List.map_congr_left fun r _ => block_weight h hm hn (by omega : 0 < r + 2)

/-- Proper repetitions contribute at strictly smaller positive first
indices. Equality on those indices suffices to compare the entire tail. -/
theorem lower_congr {E F : Table} {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (ih : ∀ u, u < m → ∀ v, 0 < u → 0 < v → E u v = F u v) :
    lower E m n = lower F m n := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  change contribution E m n (r+2) = contribution F m n (r+2)
  unfold contribution
  by_cases divides : (r+2) ∣ m ∧ (r+2) ∣ n
  · have hdm := Nat.div_pos (Nat.le_of_dvd hm divides.1) (by omega : 0 < r+2)
    have hdn := Nat.div_pos (Nat.le_of_dvd hn divides.2) (by omega : 0 < r+2)
    have lt := Nat.div_lt_self hm (by omega : 1 < r+2)
    rw [if_pos divides, if_pos divides, ih _ lt _ hdm hdn]
  · rw [if_neg divides, if_neg divides]

/-- Integral logarithmic coefficients determine every positive exponent. -/
theorem exponents_unique {E F : Table}
    (eq : ∀ m n, 0 < m → 0 < n → logCoeff E m n = logCoeff F m n)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n) : E m n = F m n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    have h := eq m n hm hn
    unfold logCoeff at h
    rw [lower_congr hm hn ih] at h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)

/-- Theorem 243.2. The enumeration and the external denominator
coefficients together fix all positive cycle counts. -/
theorem positive_counts {words cycles : Catalogue W} (h : OrbitCatalogue words cycles)
    (b : DenominatorCoefficients words) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (cycles m n).length = W (m * n) := by
  apply exponents_unique (E := count cycles) (F := fun i j => W (i*j)) _ m n hm hn
  intro u v hu hv
  exact (cycle_log_coefficient h hu hv).symm.trans (b u v hu hv)

end R2D243.Cycles
