import Std

/-!
# Addendum 264. What makes two replacements interact?

Counts are natural numbers. Cross products compare the replacement ratios
without division. Each entry of a list of groups represents one distinct
occurrence, so repeated entries are allowed.
-/

namespace R2D.A264

section Continuations

variable {X R T A : Type}

/-- A reading retains all the answers required for a family of tests. -/
def Sufficient (read : X → R) (F : X → T → Nat) : Prop :=
  ∃ answer : R → T → Nat, ∀ x t, answer (read x) t = F x t

/-- The representatives agree test by test. -/
def SameProfile (F : X → T → Nat) (x y : X) : Prop :=
  ∀ t, F x t = F y t

/-- Decode by the first matching representative, returning zero off the image. -/
def recover [DecidableEq R] (read : X → R) (F : X → T → Nat)
    (r : R) (t : T) : List X → Nat
  | [] => 0
  | x :: xs => if read x = r then F x t else recover read F r t xs

theorem recover_correct [DecidableEq R] {read : X → R} {F : X → T → Nat}
    (same : ∀ x y, read x = read y → SameProfile F x y)
    (xs : List X) (x : X) (hx : x ∈ xs) (t : T) :
    recover read F (read x) t xs = F x t := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [recover]
    split
    · exact same _ _ ‹read y = read x› t
    · apply ih
      rcases List.mem_cons.mp hx with rfl | h
      · exact False.elim (‹¬read x = read x› rfl)
      · exact h

/-- The exact criterion for a finite catalogue, without selecting representatives
by choice. Tests may themselves form an infinite family. -/
theorem sufficient_iff [DecidableEq R] (read : X → R) (F : X → T → Nat)
    (xs : List X) (cover : ∀ x, x ∈ xs) :
    Sufficient read F ↔ ∀ x y, read x = read y → SameProfile F x y := by
  constructor
  · rintro ⟨answer,h⟩ x y e t
    rw [← h x t, ← h y t, e]
  · intro same
    exact ⟨fun r t => recover read F r t xs, fun x t => recover_correct same xs x (cover x) t⟩

/-- If the tests include prefixing a permitted step, a common finite sequence
of steps preserves agreement of the profiles. -/
theorem profile_after_steps (F : X → T → Nat) (step : X → A → X)
    (prepend : A → T → T) (prefix_ok : ∀ x a t, F (step x a) t = F x (prepend a t))
    (w : List A) {x y : X} (h : SameProfile F x y) :
    SameProfile F (w.foldl step x) (w.foldl step y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    intro t
    rw [prefix_ok, prefix_ok, h]

/-- Equality against one fixed positive exterior count suffices for every
two-record exchange. The center is toggled between its two readings. -/
theorem comparison_at_anchor (c₀ c₁ : X → Nat) (r : X) (hr : 0 < c₀ r) :
    (∀ x y, c₀ x * c₁ y = c₁ x * c₀ y) ↔
      ∀ x, c₀ r * c₁ x = c₁ r * c₀ x := by
  constructor
  · exact fun h => h r
  · intro h x y
    apply Nat.mul_left_cancel hr
    calc
      _ = c₀ x * (c₀ r * c₁ y) := by ac_rfl
      _ = c₀ x * (c₁ r * c₀ y) := by rw [h]
      _ = (c₁ r * c₀ x) * c₀ y := by ac_rfl
      _ = _ := by rw [← h x, Nat.mul_assoc]

end Continuations

section Groups

variable {S : Type}

/-- The six possible directions, with 0 denoting 34. Every site in a group
tests the same direction. -/
def admits (x : S → Bool) (H : List S) (d : Fin 6) : Bool :=
  H.all fun i => (d == 0) || x i

def choices (x : S → Bool) (H : List S) : Nat :=
  (List.finRange 6).countP (admits x H)

theorem choices_rule (x : S → Bool) (H : List S) :
    choices x H = if H.all x then 6 else 1 := by
  have count : admits x H = fun d => (d == 0) || H.all x := by
    funext d
    by_cases h : d = 0
    · subst d
      simp [admits, List.all_eq_true]
    · have hd : (d == 0) = false := by simpa using h
      simp [admits, hd]
  unfold choices
  rw [count]
  cases H.all x <;> rfl

/-- Independent composition once the tested readings are fixed. -/
def W (groups : List (List S)) (x : S → Bool) : Nat :=
  groups.foldr (fun H n => choices x H * n) 1

def openCount (groups : List (List S)) (x : S → Bool) : Nat :=
  groups.countP fun H => H.all x

theorem W_power (groups : List (List S)) (x : S → Bool) :
    W groups x = 6 ^ openCount groups x := by
  unfold openCount W
  induction groups with
  | nil => rfl
  | cons H tail ih =>
    rw [List.foldr_cons, choices_rule, List.countP_cons, ih, Nat.pow_add]
    cases H.all x <;> simp [Nat.mul_comm]

variable [DecidableEq S]

/-- Set i and j to the two specified readings, holding all other sites fixed. -/
def setPair (i j : S) (x : S → Bool) (a b : Bool) (k : S) : Bool :=
  if k = i then a else if k = j then b else x k

def active (i j : S) (x : S → Bool) (H : List S) : Bool :=
  decide (i ∈ H) && decide (j ∈ H) && H.all (setPair i j x true true)

def sharedCount (groups : List (List S)) (i j : S) (x : S → Bool) : Nat :=
  groups.countP (active i j x)

theorem group_open {i j : S} (hij : i ≠ j) (x : S → Bool) (a b : Bool) (H : List S) :
    H.all (setPair i j x a b) =
      ((!(decide (i ∈ H)) || a) && (!(decide (j ∈ H)) || b) &&
        H.all (setPair i j x true true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, setPair]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hi : i ∈ H
      · exact Or.inr (by simpa using h i hi)
      · exact Or.inl hi
    · by_cases hj : j ∈ H
      · exact Or.inr (by simpa [Ne.symm hij] using h j hj)
      · exact Or.inl hj
    · intro k hk
      specialize h k hk
      by_cases hki : k = i
      · simp [hki]
      by_cases hkj : k = j
      · simp [hkj]
      · simpa [hki,hkj] using h
  · rintro ⟨⟨hi, hj⟩, h⟩ k hk
    by_cases ki : k = i
    · subst k
      simpa using (hi.resolve_left (fun n => n hk))
    by_cases kj : k = j
    · subst k
      simpa [ki] using (hj.resolve_left (fun n => n hk))
    · simpa [ki, kj] using h k hk

/-- A single group contributes either zero or one to the exponent difference. -/
theorem group_exponent {i j : S} (hij : i ≠ j) (x : S → Bool) (H : List S) :
    ((if H.all (setPair i j x false false) then 1 else 0) +
     (if H.all (setPair i j x true true) then 1 else 0) : Nat) =
    (if active i j x H then 1 else 0) +
     ((if H.all (setPair i j x false true) then 1 else 0) +
      (if H.all (setPair i j x true false) then 1 else 0)) := by
  rw [group_open hij x false false, group_open hij x false true, group_open hij x true false]
  unfold active
  cases decide (i ∈ H) <;> cases decide (j ∈ H) <;>
    cases H.all (setPair i j x true true) <;> rfl

theorem exponent_balance (groups : List (List S)) {i j : S} (hij : i ≠ j)
    (x : S → Bool) :
    openCount groups (setPair i j x false false) + openCount groups (setPair i j x true true) =
    sharedCount groups i j x +
      (openCount groups (setPair i j x false true) + openCount groups (setPair i j x true false)) := by
  unfold openCount sharedCount
  induction groups with
  | nil => rfl
  | cons H tail ih =>
    simp only [List.countP_cons]
    have hh := group_exponent hij x H
    omega

/-- Index each cell by the two specified readings at i and j. -/
def cells (groups : List (List S)) (i j : S) (x : S → Bool) (a b : Bool) : Nat :=
  W groups (setPair i j x a b)

def PowerRule (T : Bool → Bool → Nat) (n : Nat) : Prop :=
  T false false * T true true = 6 ^ n * (T false true * T true false)

/-- The exact count identity, for any finite list of groups. -/
theorem cross_power (groups : List (List S)) {i j : S} (hij : i ≠ j)
    (x : S → Bool) : PowerRule (cells groups i j x) (sharedCount groups i j x) := by
  unfold PowerRule cells
  simp only [W_power, ← Nat.pow_add, exponent_balance groups hij x]

/-- Any site weights and any fixed normalization cancel in the comparison. -/
theorem PowerRule.rescale {T : Bool → Bool → Nat} {n : Nat} (hT : PowerRule T n)
    (p q : Bool → Nat) : PowerRule (fun a b => p a * q b * T a b) n := by
  unfold PowerRule at *
  dsimp only
  calc
    _ = (p false * q false * p true * q true) * (T false false * T true true) := by ac_rfl
    _ = _ := by rw [hT]; ac_rfl

def Interact (T : Bool → Bool → Nat) : Prop :=
  T false false * T true true ≠ T false true * T true false

theorem PowerRule.detect {T : Bool → Bool → Nat} {n : Nat} (hT : PowerRule T n)
    (pos : ∀ a b, 0 < T a b) : Interact T ↔ 0 < n := by
  unfold Interact
  unfold PowerRule at hT
  rw [hT]
  constructor
  · intro ne
    cases n with
    | zero => simp at ne
    | succ n => exact Nat.zero_lt_succ _
  · intro hn he
    have hpos := Nat.mul_pos (pos false true) (pos true false)
    have hpow : 6 ^ n = 1 := Nat.mul_right_cancel hpos (he.trans (Nat.one_mul _).symm)
    cases n with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ] at hpow
      omega

/-- At a specified background, an interaction is present exactly when
at least one group is shared and all its other readings are open. -/
theorem interaction_iff (groups : List (List S)) {i j : S} (hij : i ≠ j)
    (x : S → Bool) : Interact (cells groups i j x) ↔
      ∃ H ∈ groups, i ∈ H ∧ j ∈ H ∧ H.all (setPair i j x true true) = true := by
  have pos : ∀ a b, 0 < cells groups i j x a b := by
    intro a b
    unfold cells
    rw [W_power]
    exact Nat.pow_pos (by decide)
  rw [(cross_power groups hij x).detect pos]
  simp only [sharedCount, List.countP_pos_iff, active, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

/-- The interaction graph across all possible backgrounds is exactly the
graph of common occurrence membership. -/
theorem some_background_iff (groups : List (List S)) {i j : S} (hij : i ≠ j) :
    (∃ x, Interact (cells groups i j x)) ↔ ∃ H ∈ groups, i ∈ H ∧ j ∈ H := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨H, hH, hi, hj, _⟩ := (interaction_iff groups hij x).mp hx
    exact ⟨H, hH, hi, hj⟩
  · rintro ⟨H, hH, hi, hj⟩
    refine ⟨fun _ => true, (interaction_iff groups hij _).mpr ⟨H, hH, hi, hj, ?_⟩⟩
    simp [List.all_eq_true, setPair]

end Groups

section Catalogue

/-- Indices 0 and 5 denote 34 and 12, respectively. -/
def mark (d : Fin 6) : List Nat :=
  match d.val with
  | 0 => [3,4]
  | 1 => [1,3]
  | 2 => [1,4]
  | 3 => [2,3]
  | 4 => [2,4]
  | _ => [1,2]

/-- Each of the four switches must appear both on and off. -/
def tripleOK (a b c : Fin 6) : Bool :=
  [1,2,3,4].all fun i =>
    let on := fun d => (mark d).contains i
    (on a || on b || on c) && (!(on a) || !(on b) || !(on c))

def peerTest (x : Bool) (d : Fin 6) : Bool :=
  tripleOK 5 (if x then 0 else 5) d

theorem peer_test_rule : ∀ (x : Bool) (d : Fin 6), peerTest x d = ((d == 0) || x) := by
  decide

theorem admits_iff_peer_test {S : Type} (x : S → Bool) (H : List S) (d : Fin 6) :
    admits x H d = H.all (fun i => peerTest (x i) d) := by
  simp only [admits, peer_test_rule]

/-- The four entries are in 00, 01, 10, 11 order. -/
def table (T : Bool → Bool → Nat) : List Nat :=
  [T false false, T false true, T true false, T true true]

theorem shared_example :
    table (cells [[0,1]] 0 1 (fun _ : Nat => false)) = [1,1,1,6] := by
  decide

theorem separate_example :
    table (cells [[0],[1]] 0 1 (fun _ : Nat => false)) = [1,6,6,36] := by
  decide

theorem three_site_example :
    let G := [[0,1],[0,1],[1,2],[0,1,2]]
    table (cells G 0 2 (fun _ : Nat => false)) = [1,1,1,1] ∧
    table (cells G 0 2 (fun _ : Nat => true)) = [1,6,36,1296] := by
  decide

end Catalogue

section Totals

/-- At fixed-total exchanges, a factor depending only on the total cancels. -/
theorem same_total_cancel (a b c d g : Nat) (hg : 0 < g) :
    (g * a) * d = (g * b) * c ↔ a * d = b * c := by
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact ⟨Nat.mul_left_cancel hg, congrArg (g * ·)⟩

/-- A paired exchange across adjacent totals forces the same successive
ratio as at zero. The relation is required only where both totals exist. -/
theorem adjacent_totals (G : Nat → Nat) (N : Nat)
    (positive : ∀ k, k ≤ N → 0 < G k)
    (exchange : ∀ k, k + 2 ≤ N → G k * G (k + 2) = G (k + 1) * G (k + 1))
    (k : Nat) (hk : k < N) :
    G 0 * G (k+1) = G 1 * G k := by
  induction k with
  | zero => exact Nat.mul_comm _ _
  | succ k ih =>
    apply Nat.mul_left_cancel (positive k (by omega))
    calc
      G k * (G 0 * G (k+2)) = G 0 * (G k * G (k+2)) := by ac_rfl
      _ = G 0 * (G (k+1) * G (k+1)) := by rw [exchange k hk]
      _ = (G 0 * G (k+1)) * G (k+1) := by rw [Nat.mul_assoc]
      _ = (G 1 * G k) * G (k+1) := by rw [ih (by omega)]
      _ = G k * (G 1 * G (k+1)) := by ac_rfl

/-- Cleared form of G(k) = G(0) (G(1)/G(0))^k. -/
theorem geometric_residual (G : Nat → Nat) (N : Nat)
    (positive : ∀ k, k ≤ N → 0 < G k)
    (exchange : ∀ k, k + 2 ≤ N → G k * G (k + 2) = G (k + 1) * G (k + 1))
    (k : Nat) (hk : k ≤ N) :
    G 0 ^ k * G k = G 0 * G 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = G 0 ^ k * (G 0 * G (k+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = G 0 ^ k * (G 1 * G k) := by rw [adjacent_totals G N positive exchange k hk]
      _ = (G 0 ^ k * G k) * G 1 := by ac_rfl
      _ = _ := by rw [ih (by omega), Nat.pow_succ, Nat.mul_assoc]

/-- Inversion of both mark values eliminates the residual field. -/
theorem symmetric_residual (G : Nat → Nat) (N : Nat)
    (positive : ∀ k, k ≤ N → 0 < G k)
    (exchange : ∀ k, k + 2 ≤ N → G k * G (k + 2) = G (k + 1) * G (k + 1))
    (symm : ∀ k, k ≤ N → G (N-k) = G k)
    (k : Nat) (hk : k ≤ N) :
    G k = G 0 := by
  cases N with
  | zero => rw [show k = 0 by omega]
  | succ N =>
    have last := adjacent_totals G (N+1) positive exchange N (by omega)
    have top : G (N+1) = G 0 := symm 0 (by omega)
    have prev : G N = G 1 := symm 1 (by omega)
    rw [top, prev] at last
    have sq {a b : Nat} (p : 0 < a) (q : 0 < b) (h : a < b) : a * a < b * b :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h p) (Nat.mul_lt_mul_of_pos_right h q)
    have first : G 0 = G 1 := by
      rcases Nat.lt_trichotomy (G 0) (G 1) with h | h | h
      · have lt := sq (positive _ (by omega)) (positive _ (by omega)) h
        omega
      · exact h
      · have lt := sq (positive _ (by omega)) (positive _ (by omega)) h
        omega
    have decomp := geometric_residual G (N+1) positive exchange k hk
    rw [← first, Nat.mul_comm (G 0) (G 0 ^ k)] at decomp
    exact Nat.mul_left_cancel (Nat.pow_pos (positive 0 (by omega))) decomp

end Totals

end R2D.A264
