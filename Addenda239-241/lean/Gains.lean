import Std

/-!
# R²D 241. From finite counts to a comparison of gains
Josh E. Baker, December 2026.

The hypotheses are explicit. The calculation works in any cancellative
commutative additive monoid in which multiplication by a positive integer
is injective. In the paper the quantities are real logarithms. No theorem
identifies a physical horizon with a particular finite representation.
-/

namespace R2D.A241.Gain

variable {A : Type} [Add A] [Zero A]

def times (n : Nat) (x : A) : A :=
  match n with
  | 0 => 0
  | k+1 => times k x + x

def total (n : Nat) (f : Nat → A) : A :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

structure Laws (A : Type) [Add A] [Zero A] : Prop where
  assoc (x y z : A) : x + y + z = x + (y + z)
  swap (x y : A) : x + y = y + x
  unit (x : A) : x + 0 = x
  cancel (x y z : A) : x + y = x + z → y = z
  scale (n : Nat) (x y : A) : 0 < n → times n x = times n y → x = y

variable (L : Laws A)
include L

theorem shuffle (a b c : A) : a + b + c = a + c + b := by
  rw [L.assoc, L.swap b c, ← L.assoc]

theorem transpose (a b c d : A) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [← L.assoc, shuffle L a b c, L.assoc (a+c)]

theorem times_zero (n : Nat) : times n (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih, L.unit]

theorem split_times (n m : Nat) (a : A) :
    times (n+m) a = times n a + times m a := by
  induction m with
  | zero => exact (L.unit _).symm
  | succ m ih =>
    rw [Nat.add_succ, times, ih]
    exact L.assoc (times n a) (times m a) a

theorem times_add (n : Nat) (a b : A) :
    times n (a+b) = times n a + times n b := by
  induction n with
  | zero => exact (L.unit _).symm
  | succ n ih =>
    simp only [times, ih]
    exact transpose L _ _ _ _

theorem repeats_injective {x : A} (hx : x ≠ 0) {i j : Nat}
    (e : times i x = times j x) : i = j := by
  have noMore : ∀ a b, times a x = times b x → a < b → False := by
    intro a b h hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
    have pos : 0 < d := by omega
    rw [hd, split_times L] at h
    apply hx
    apply L.scale d x 0 pos
    rw [times_zero L]
    exact L.cancel _ _ _ (h.symm.trans (L.unit _).symm)
  have h1 : ¬ i < j := noMore i j e
  have h2 : ¬ j < i := noMore j i e.symm
  omega

/-- d/e is the mean size of the fibers. This is the log form of
    d * Wnext = e * p * W, without any division in Lean. -/
theorem log_of_step (log : Nat → A)
    (mul : ∀ a b, 0 < a → 0 < b → log (a*b) = log a + log b)
    {w next d e p : Nat} (hw : 0 < w) (hn : 0 < next) (hd : 0 < d)
    (he : 0 < e) (hp : 0 < p) (mass : d * next = e * (p * w))
    {u : A} (fraction : u + log e = log d) :
    log next + u = log w + log p := by
  have eq := congrArg log mass
  rw [mul d next hd hn, mul e _ he (Nat.mul_pos hp hw), mul p w hp hw,
    ← fraction, L.swap u, L.assoc, L.swap u, L.swap (log p)] at eq
  exact L.cancel _ _ _ eq

theorem telescope (s u : Nat → A) (b : A) (n : Nat)
    (steps : ∀ i, i < n → s (i+1) + u i = s i + b) :
    s n + total n u = s 0 + times n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ← L.assoc, shuffle L, steps n (by omega), shuffle L,
      ih (fun i hi => steps i (by omega)), times, L.assoc]

/-- s is log multiplicity, u is log mean fiber size at each step,
    b is log branching, v the average log fiber size and g the difference b-v. -/
theorem passage (s u : Nat → A) (n : Nat) {b v g delta : A}
    (steps : ∀ i, i < n → s (i+1) + u i = s i + b)
    (average : total n u = times n v) (unitGain : g + v = b)
    (endpoints : s 0 + delta = s n) : delta = times n g := by
  have h := telescope L s u b n steps
  rw [average, ← unitGain, times_add L, ← endpoints, L.assoc] at h
  have eq := L.cancel _ _ _ h
  rw [L.swap delta, L.swap (times n g)] at eq
  exact L.cancel _ _ _ eq

theorem nonzero_gain {delta g : A} {n : Nat} (hd : delta ≠ 0)
    (h : delta = times n g) : g ≠ 0 := by
  intro hz
  rw [hz, times_zero L] at h
  exact hd h

/-- Within a nonzero endpoint comparison, knowing the count is equivalent
    to knowing the average log identification when the branching is fixed. -/
theorem count_iff_mean {delta b g h u v : A} {i j : Nat}
    (hi : 0 < i) (hd : delta ≠ 0)
    (a : delta = times i g) (a' : delta = times j h)
    (r : g + u = b) (r' : h + v = b) :
    i = j ↔ u = v := by
  have eq := a.symm.trans a'
  have rr := r.trans r'.symm
  constructor
  · intro ij
    subst j
    have gh := L.scale i g h hi eq
    rw [gh] at rr
    exact L.cancel _ _ _ rr
  · intro uv
    rw [uv, L.swap g, L.swap h] at rr
    have gh := L.cancel _ _ _ rr
    rw [← gh] at eq
    exact repeats_injective L (nonzero_gain L hd a) eq

theorem zero_gain_iff {n : Nat} (hn : 0 < n) {g : A} :
    times n g = (0 : A) ↔ g = 0 := by
  constructor
  · intro h
    exact L.scale n _ _ hn (h.trans (times_zero L n).symm)
  · intro h
    rw [h, times_zero L]

end R2D.A241.Gain
