import Std

/-!
# 251. What Must Langlands Preserve?

The finite return identity is computed in the basis e_x - e_{s(y)}
of each fibre (omit the zero vector). The coefficient recursion is over
integers. Orbit lengths for a five-cycle are recorded as count data.
-/

namespace R2D.Addendum251

variable {X Y : Type}

def indicator [DecidableEq X] (x y : X) : Int := if x = y then 1 else 0

def fixed [DecidableEq X] (f : X → X) : List X → Int
  | [] => 0
  | x :: xs => indicator (f x) x + fixed f xs

def diagonal [DecidableEq X] (f : X → X) (ref : X) : List X → Int
  | [] => 0
  | x :: xs => indicator (f x) x - indicator (f ref) x + diagonal f ref xs

theorem diagonal_count [DecidableEq X] (f : X → X) (ref : X) (xs : List X) :
    diagonal f ref xs = fixed f xs - (xs.count (f ref) : Int) := by
  induction xs with
  | nil => simp [diagonal, fixed]
  | cons x xs ih =>
    rw [diagonal, fixed, ih, List.count_cons]
    by_cases e : x = f ref
    · simp [indicator, e]; omega
    · simp [indicator, e, Ne.symm e]; omega

theorem one_occurrence [DecidableEq X] {x : X} {xs : List X} (nd : xs.Nodup) (h : x ∈ xs) :
    xs.count x = 1 := by
  induction xs with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
    by_cases e : a = x
    · subst a
      simp [List.count_eq_zero_of_not_mem ha]
    · rw [List.count_cons_of_ne e]
      exact ih hl ((List.mem_cons.mp h).resolve_left (Ne.symm e))

theorem fibre_trace [DecidableEq X] [DecidableEq Y]
    (f : X → X) (g : Y → Y) (π : X → Y) (s : Y → X)
    (comm : ∀ x, π (f x) = g (π x)) (sec : ∀ y, π (s y) = y)
    (y : Y) (xs : List X) (nd : xs.Nodup) (fib : ∀ x, x ∈ xs ↔ π x = y) :
    diagonal f (s y) xs = fixed f xs - indicator (g y) y := by
  rw [diagonal_count]
  have h : f (s y) ∈ xs ↔ g y = y := by rw [fib, comm, sec]
  by_cases e : g y = y
  · simp [one_occurrence nd (h.mpr e), indicator, e]
  · simp [List.count_eq_zero_of_not_mem (mt h.mp e), indicator, e]

theorem fixed_append [DecidableEq X] (f : X → X) (l r : List X) :
    fixed f (l ++ r) = fixed f l + fixed f r := by
  induction l with
  | nil => simp [fixed]
  | cons x xs ih => simp [fixed, ih, Int.add_assoc]

theorem return_identity [DecidableEq X] [DecidableEq Y]
    (f : X → X) (g : Y → Y) (π : X → Y) (s : Y → X)
    (comm : ∀ x, π (f x) = g (π x)) (sec : ∀ y, π (s y) = y)
    (L : Y → List X) (nd : ∀ y, (L y).Nodup) (fib : ∀ y x, x ∈ L y ↔ π x = y)
    (ys : List Y) :
    (ys.map (fun y => diagonal f (s y) (L y))).sum =
    fixed f (ys.flatMap L) - fixed g ys := by
  induction ys with
  | nil => simp [fixed]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, fixed_append, fixed,
        fibre_trace f g π s comm sec y _ (nd y) (fib y)]
    omega

def repeatMap (f : X → X) : Nat → X → X
  | 0 => id
  | n+1 => fun x => f (repeatMap f n x)

theorem class_power (f : X → X) (g : Y → Y) (π : X → Y)
    (comm : ∀ x, π (f x) = g (π x)) (n : Nat) (x : X) :
    π (repeatMap f n x) = repeatMap g n (π x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatMap, comm, ih]

theorem return_tower (a b c : Int) : a - c = (a - b) + (b - c) := by omega

/- The lower-order terms in n Lₙ = Dₙ + Σ (Dⱼ Lₙ₋ⱼ), 1 ≤ j < n. -/
def lower (D L : Nat → Int) (n : Nat) :=
  ((List.range (n-1)).map (fun k => D (k+1) * L (n-(k+1)))).sum

def Match (D L : Nat → Int) : Prop :=
  L 0 = 1 ∧ ∀ n : Nat, 0 < n → (n : Int) * L n = D n + lower D L n

theorem same_factor_iff {D E L M : Nat → Int} (h : Match D L) (j : Match E M) :
    L = M ↔ ∀ n, 0 < n → D n = E n := by
  constructor
  · intro e
    subst M
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have key : lower D L n = lower E L n := by
        unfold lower
        apply congrArg List.sum
        apply List.map_congr_left
        intro k hk
        have := List.mem_range.mp hk
        rw [ih (k+1) (by omega) (by omega)]
      have h1 := h.2 n hn
      have h2 := j.2 n hn
      omega
  · intro e
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      · subst n
        exact h.1.trans j.1.symm
      have key : lower D L n = lower E M n := by
        unfold lower
        apply congrArg List.sum
        apply List.map_congr_left
        intro k hk
        have := List.mem_range.mp hk
        rw [e (k+1) (by omega), ih (n-(k+1)) (by omega)]
      apply Int.eq_of_mul_eq_mul_left (a := (n : Int)) (by omega)
      rw [h.2 n (by omega), j.2 n (by omega), key, e n (by omega)]


/- The finite orbit obstruction. Singleton fibres have already been deleted.
   A cycle of prime length p acts on the list of active classes. If a class
   moves, p classes move. On a fixed fibre the same alternative holds. -/

def many (w : X → Nat) (ys : List X) := (ys.map w).sum

theorem active_lower (w : X → Nat) (ys : List X) (h : ∀ y ∈ ys, 2 ≤ w y) :
    2 * ys.length ≤ many w ys := by
  induction ys with
  | nil => simp [many]
  | cons y ys ih =>
    have a := h y (by simp)
    have b := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    simp only [many, List.map_cons, List.sum_cons, List.length_cons] at b ⊢
    omega

theorem fibre_upper (w : X → Nat) (ys : List X) (h : ∀ y ∈ ys, 2 ≤ w y)
    (y : X) (hy : y ∈ ys) : w y + 2 * ys.length ≤ many w ys + 2 := by
  induction ys with
  | nil => simp at hy
  | cons a l ih =>
    have rest : ∀ x ∈ l, 2 ≤ w x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a (by simp)
    rcases List.mem_cons.mp hy with hy | hy
    · subst a
      have b := active_lower w l rest
      simp only [many, List.map_cons, List.sum_cons, List.length_cons] at b ⊢
      omega
    · have b := ih rest hy
      simp only [many, List.map_cons, List.sum_cons, List.length_cons] at b ⊢
      omega

/-- A negative trace of a p-cycle at rank p-1 forces one active class.
The orbit implications below are weaker than the prime-order orbit law. -/
theorem forces_one (p : Nat) (ys : List X) (w u : X → Nat) (m : Nat)
    (active : ∀ y ∈ ys, 2 ≤ w y)
    (rank : many w ys + 1 = ys.length + p)
    (classOrbit : m = ys.length ∨ p ≤ ys.length)
    (fibreOrbit : m = ys.length → ∀ y ∈ ys, u y = w y ∨ p ≤ w y)
    (neg : many u ys < m) : ys.length = 1 := by
  have low := active_lower w ys active
  have hm : m = ys.length := by omega
  by_cases hne : ys.length = 1
  · exact hne
  have he : many u ys = many w ys := by
    unfold many
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    have := fibre_upper w ys active y hy
    rcases fibreOrbit hm y hy with e | e
    · exact e
    · omega
  omega

theorem no_common_quintic (ys : List X) (w u : X → Nat) (m a b : Nat)
    (active : ∀ y ∈ ys, 2 ≤ w y)
    (rank : many w ys = ys.length + 4)
    (classOrbit : m = ys.length ∨ 5 ≤ ys.length)
    (fibreOrbit : m = ys.length → ∀ y ∈ ys, u y = w y ∨ 5 ≤ w y)
    (at2 : (many u ys : Int) - m = -1)
    (classBound : b ≤ ys.length)
    (at89 : (a : Int) - b = -2) : False := by
  have := forces_one 5 ys w u m active (by omega) classOrbit fibreOrbit (by omega)
  omega

/- The signed pair completion. The Boolean is true for a reversal. -/
def liftPair (g : X → X) (flip : Bool) (p : X × Bool) : X × Bool :=
  (g p.1, flip ^^ p.2)

def sign (flip : Bool) : Int := if flip then -1 else 1

def parity : Nat → Bool → Bool
  | 0, _ => false
  | n+1, b => b ^^ parity n b

theorem pair_comp (f g : X → X) (a b : Bool) (p : X × Bool) :
    liftPair f a (liftPair g b p) = liftPair (f ∘ g) (a ^^ b) p := by
  rcases p with ⟨x,t⟩
  cases a <;> cases b <;> cases t <;> rfl

theorem pair_power (g : X → X) (b : Bool) (n : Nat) (p : X × Bool) :
    repeatMap (liftPair g b) n p = liftPair (repeatMap g n) (parity n b) p := by
  induction n with
  | zero => rcases p with ⟨x,t⟩; cases t <;> rfl
  | succ n ih => simp only [repeatMap, ih, pair_comp, parity]; rfl

def pairs (ys : List X) := ys.flatMap (fun y => [(y,false), (y,true)])

theorem pair_fixed [DecidableEq X] (g : X → X) (b : Bool) (ys : List X) :
    fixed (liftPair g b) (pairs ys) - fixed g ys = sign b * fixed g ys := by
  induction ys with
  | nil => simp [pairs, fixed]
  | cons y ys ih =>
    cases b <;> by_cases e : g y = y <;>
      simp [pairs, fixed, indicator, liftPair, sign, e] at ih ⊢ <;> omega

theorem signed_completion [DecidableEq X] (g : X → X) (b : Bool) (n : Nat) (ys : List X) :
    fixed (repeatMap (liftPair g b) n) (pairs ys) - fixed (repeatMap g n) ys =
    sign (parity n b) * (fixed (repeatMap g n) ys - 1) + sign (parity n b) := by
  rw [funext (pair_power g b n), pair_fixed, Int.mul_sub, Int.mul_one]
  omega

theorem det_sign (b : Bool) : sign b ^ 4 * sign b = sign b := by
  cases b <;> decide

theorem local_pairs (r : Nat) :
    (if r % 2 = 0 then (8 : Int) else 2) - 4 =
      if r % 2 = 0 then (4 : Int) else -2 := by split <;> decide

theorem square_check : (54 : Nat)^44 % 89 = 88 := by decide


/- Deriving the quintic obstruction directly on actions, without orbit data. -/
theorem distinct_bound [DecidableEq X] (xs ys : List X) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp nd
    have h : a ∈ ys := sub (List.mem_cons_self ..)
    have rest : xs ⊆ ys.erase a := by
      intro b hb
      have neq : b ≠ a := by intro e; subst b; exact ha hb
      exact (List.mem_erase_of_ne neq).mpr (sub (List.mem_cons_of_mem a hb))
    have l := ih (ys.erase a) hx rest
    rw [List.length_erase_of_mem h] at l
    have pos : 0 < ys.length := List.length_pos_of_mem h
    rw [List.length_cons]
    omega

theorem short_cycle [DecidableEq X] (f : X → X) (l : List X)
    (stable : ∀ x ∈ l, f x ∈ l)
    (order : ∀ x, f (f (f (f (f x)))) = x)
    (small : l.length < 5) (x : X) (h : x ∈ l) : f x = x := by
  by_cases e : f x = x
  · exact e
  have h5 := order x
  have h1 := stable x h
  have h2 := stable _ h1
  have h3 := stable _ h2
  have h4 := stable _ h3
  have nd : [x, f x, f (f x), f (f (f x)), f (f (f (f x)))].Nodup := by
    simp [List.nodup_cons]
    have step {a b : X} (h : a ≠ b) : f a ≠ f b := by
      intro t
      apply h
      calc
        a = f (f (f (f (f a)))) := (order a).symm
        _ = f (f (f (f (f b)))) := congrArg (fun z => f (f (f (f z)))) t
        _ = b := order b
    have p1 := Ne.symm e
    have p2 : x ≠ f (f x) := by
      intro t
      rw [← t, ← t] at h5
      exact e h5
    have p3 : x ≠ f (f (f x)) := by
      intro t
      rw [← t] at h5
      exact p2 h5.symm
    have p4 : x ≠ f (f (f (f x))) := by
      intro t
      rw [← t] at h5
      exact e h5
    exact ⟨⟨p1,p2,p3,p4⟩,⟨step p1,step p2,step p3⟩,⟨step (step p1),step (step p2)⟩,
      step (step (step p1))⟩
  have sub : [x, f x, f (f x), f (f (f x)), f (f (f (f x)))] ⊆ l := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have b := distinct_bound _ _ nd sub
  simp only [List.length_cons, List.length_nil] at b
  omega

theorem fixed_bounds [DecidableEq X] (f : X → X) (l : List X) :
    0 ≤ fixed f l ∧ fixed f l ≤ l.length := by
  induction l with
  | nil => simp [fixed]
  | cons a l ih =>
    rw [fixed, List.length_cons]
    unfold indicator
    split <;> omega

theorem fixed_all [DecidableEq X] (f : X → X) (l : List X)
    (h : ∀ x ∈ l, f x = x) : fixed f l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := h a (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp [fixed, indicator, e, this, Int.add_comm]

theorem many_length (L : Y → List X) (ys : List Y) :
    many (fun y => (L y).length) ys = (ys.flatMap L).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [many, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    rw [ih]

/-- An actual action on arbitrary lists of fibres. Even the second action
need not preserve the fibres for the lower trace bound to apply. -/
theorem no_simultaneous_action [DecidableEq X] [DecidableEq Y]
    (ys : List Y) (L : Y → List X) (f u : X → X) (g v : Y → Y)
    (active : ∀ y ∈ ys, 2 ≤ (L y).length)
    (rank : (ys.flatMap L).length = ys.length + 4)
    (closed : ∀ y ∈ ys, g y ∈ ys)
    (carry : ∀ y ∈ ys, ∀ x ∈ L y, f x ∈ L (g y))
    (orderX : ∀ x, f (f (f (f (f x)))) = x)
    (orderY : ∀ y, g (g (g (g (g y)))) = y)
    (at2 : fixed f (ys.flatMap L) - fixed g ys = -1)
    (at89 : fixed u (ys.flatMap L) - fixed v ys = -2) : False := by
  have n := active_lower (fun y => (L y).length) ys active
  rw [many_length] at n
  have b := fixed_bounds u (ys.flatMap L)
  have c := fixed_bounds v ys
  have allG := short_cycle g ys closed orderY (by omega)
  have allF (x : X) (hx : x ∈ ys.flatMap L) : f x = x := by
    obtain ⟨y,hy,hs⟩ := List.mem_flatMap.mp hx
    have l := fibre_upper (fun z => (L z).length) ys active y hy
    rw [many_length] at l
    dsimp only at l
    have stay := carry y hy
    rw [allG y hy] at stay
    exact short_cycle f (L y) stay orderX (by omega) x hs
  rw [fixed_all f _ allF, fixed_all g _ allG] at at2
  omega


/-- In the completion the traces become 0 and -3. Rank five then forces
exactly five active classes, each of size two. -/
theorem forces_five_pairs [DecidableEq X] [DecidableEq Y]
    (ys : List Y) (L : Y → List X) (f u : X → X) (g v : Y → Y)
    (active : ∀ y ∈ ys, 2 ≤ (L y).length)
    (rank : (ys.flatMap L).length = ys.length + 5)
    (closed : ∀ y ∈ ys, g y ∈ ys)
    (carry : ∀ y ∈ ys, ∀ x ∈ L y, f x ∈ L (g y))
    (orderX : ∀ x, f (f (f (f (f x)))) = x)
    (orderY : ∀ y, g (g (g (g (g y)))) = y)
    (at2 : fixed f (ys.flatMap L) - fixed g ys = 0)
    (at89 : fixed u (ys.flatMap L) - fixed v ys = -3) :
    ys.length = 5 ∧ ∀ y ∈ ys, (L y).length = 2 := by
  have n := active_lower (fun y => (L y).length) ys active
  rw [many_length] at n
  have b := fixed_bounds u (ys.flatMap L)
  have c := fixed_bounds v ys
  have maxSize (y : Y) (hy : y ∈ ys) : (L y).length + ys.length ≤ 7 := by
    have l := fibre_upper (fun z => (L z).length) ys active y hy
    rw [many_length] at l
    dsimp only at l
    omega
  have five : ys.length = 5 := by
    by_cases h : 5 ≤ ys.length
    · omega
    have allG := short_cycle g ys closed orderY (by omega)
    have allF (x : X) (hx : x ∈ ys.flatMap L) : f x = x := by
      obtain ⟨y,hy,hs⟩ := List.mem_flatMap.mp hx
      have l := maxSize y hy
      have stay := carry y hy
      rw [allG y hy] at stay
      exact short_cycle f (L y) stay orderX (by omega) x hs
    rw [fixed_all f _ allF, fixed_all g _ allG] at at2
    omega
  refine ⟨five, ?_⟩
  intro y hy
  have h1 := active y hy
  have h2 := maxSize y hy
  omega

/-- Coefficients of the product of a monic cubic and a monic quadratic
in increasing degree, omitting the common leading term. -/
def mult32 (a b c d e : Int) : List Int :=
  [a*d, b*d+a*e, c*d+b*e+a, d+c*e+b, e+c]

def quinticMod (p : Int) (coeffs : List Int) := coeffs.map (fun t => t % p)

theorem quintic_at_89 :
    let a : Int := 4*26*27
    let b : Int := 4*26+4*27+26*27
    let c : Int := 4+26+27
    quinticMod 89 (mult32 a b c 20 32) = quinticMod 89 [1,1,-1,-1,0] ∧
    (32*32-4*20 : Int) % 89 = 54 := by decide

theorem quintic_at_2 :
    (∀ x : Fin 2, (x.val^5+x.val^3+x.val^2+x.val+1)%2 = 1) ∧
    (∀ a b c : Fin 2, quinticMod 2 (mult32 a.val b.val c.val 1 1) ≠
      quinticMod 2 [1,1,-1,-1,0]) := by decide

end R2D.Addendum251
