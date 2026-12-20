import R2DPartI.Realization

/-!
# A common background reading on an entire finite comparison

For two routes ending at the same upper state, their compounded P3/P5
factors must agree if that state has a single background count. On a
finite comparison with a reachable root, this condition is sufficient
even for positive integer counts. It does not assert that arbitrary
boundary labels are complete descriptions of the background.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.PartI.BackgroundRoutes
open Realization

structure Split where
  i : ℕ
  k : ℕ
  pi : 0 < i
  pk : 0 < k

def up (s : Split) := (s.i + 1) * (s.k + 1)
def down (s : Split) := s.i * s.k

theorem up_pos (s : Split) : 0 < up s := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
theorem down_pos (s : Split) : 0 < down s := Nat.mul_pos s.pi s.pk

theorem local_iff (s : Split) (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (∃ η, FiniteEfficiency η s.i s.k ∧ SecondLaw (Real.log ((v : ℝ) / u)) η) ↔
    v * down s = u * up s := by
  have f : factor s.i s.k * factor s.k s.i = (down s : ℝ) / up s := by
    rw [factor_product,down,up]
    push_cast
    rfl
  simp only [FiniteEfficiency, f, exists_eq_left]
  rw [background_cross_product (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)
    (Nat.cast_pos.mpr (up_pos s)) (Nat.cast_pos.mpr (down_pos s)), mul_comm (up s : ℝ)]
  norm_cast

variable {V : Type} (E : V → Split → V → Prop) (o : V)

/-- Numerator and denominator products from a specified root. -/
inductive Route : V → ℕ → ℕ → Prop
  | start : Route o 1 1
  | next {x y : V} {a d : ℕ} {s : Split} :
    Route x a d → E x s y → Route y (a * up s) (d * down s)

def Reaches := ∀ x, ∃ a d, Route E o x a d
def Consistent := ∀ x a d c f, Route E o x a d → Route E o x c f → a*f = c*d
def Counts (b : V → ℕ) := (∀ x, 0 < b x) ∧
  ∀ x s y, E x s y → b y * down s = b x * up s

def Laws (b : V → ℕ) := (∀ x, 0 < b x) ∧ ∀ x s y, E x s y →
  ∃ η, FiniteEfficiency η s.i s.k ∧ SecondLaw (Real.log ((b y : ℝ) / b x)) η

theorem laws_iff (b : V → ℕ) : Laws E b ↔ Counts E b := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, fun x s y e => (local_iff s _ _ (p x) (p y)).mp (h x s y e)⟩
  · rintro ⟨p,h⟩
    exact ⟨p, fun x s y e => (local_iff s _ _ (p x) (p y)).mpr (h x s y e)⟩

theorem positive {x : V} {a d : ℕ} (h : Route E o x a d) : 0 < a ∧ 0 < d := by
  induction h with
  | start => exact ⟨one_pos,one_pos⟩
  | @next _ _ _ _ s _ _ ih =>
    exact ⟨Nat.mul_pos ih.1 (up_pos s),Nat.mul_pos ih.2 (down_pos s)⟩

theorem carried {b : V → ℕ} (p : Counts E b) {x : V} {a d : ℕ}
    (h : Route E o x a d) : b x * d = b o * a := by
  induction h with
  | start => rfl
  | @next u v n t s _ e ih =>
    calc
      b v * (t * down s) = (b v * down s) * t := by ac_rfl
      _ = (b u * up s) * t := by rw [p.2 _ _ _ e]
      _ = (b u * t) * up s := by ac_rfl
      _ = b o * (n * up s) := by rw [ih, mul_assoc]

theorem necessary {b : V → ℕ} (h : Counts E b) : Consistent E o := by
  intro x a d c f r t
  apply Nat.mul_left_cancel (h.1 o)
  rw [← mul_assoc, ← carried E o h r, ← mul_assoc (b o), ← carried E o h t]
  ac_rfl

theorem common_scale (reach : Reaches E o) {b c : V → ℕ}
    (p : Counts E b) (q : Counts E c) (x : V) : b x * c o = c x * b o := by
  obtain ⟨a,d,r⟩ := reach x
  apply Nat.mul_right_cancel (positive E o r).2
  calc
    b x * c o * d = b x * d * c o := by ac_rfl
    _ = c x * d * b o := by rw [carried E o p r,carried E o q r]; ac_rfl
    _ = c x * b o * d := by ac_rfl

/-- Check only one reference route per state against its one-edge extensions. -/
def Checked (A D : V → ℕ) := ∀ x s y, E x s y →
  A x * up s * D y = A y * (D x * down s)

theorem build [Fintype V] (A D : V → ℕ) (num : ∀ x, 0 < A x)
    (den : ∀ x, 0 < D x) (check : Checked E A D) : ∃ b, Counts E b := by
  let L := ∏ x, D x
  have large : 0 < L := Finset.prod_pos (fun x _ => den x)
  have div (x : V) : D x ∣ L := Finset.dvd_prod_of_mem D (Finset.mem_univ x)
  let b := fun x => A x * (L / D x)
  have val (x : V) : b x * D x = A x * L := by
    unfold b
    rw [mul_assoc,Nat.div_mul_cancel (div x)]
  refine ⟨b,?_,?_⟩
  · intro x
    have h : 0 < b x * D x := by rw [val]; exact Nat.mul_pos (num x) large
    exact Nat.pos_of_ne_zero (by intro eq; simp [eq] at h)
  · intro x s y e
    apply Nat.mul_right_cancel (Nat.mul_pos (den x) (den y))
    calc
      b y * down s * (D x * D y) = b y * D y * (D x * down s) := by ac_rfl
      _ = A y * (D x * down s) * L := by rw [val]; ac_rfl
      _ = A x * up s * D y * L := by rw [check x s y e]
      _ = b x * D x * (up s * D y) := by rw [val]; ac_rfl
      _ = b x * up s * (D x * D y) := by ac_rfl

theorem finite_test [Fintype V] (A D : V → ℕ) (ref : ∀ x, Route E o x (A x) (D x)) :
    Consistent E o ↔ Checked E A D := by
  refine ⟨fun h x s y e => h y _ _ _ _ (.next (ref x) e) (ref y),fun h => ?_⟩
  obtain ⟨_,b⟩ := build E A D (fun x => (positive E o (ref x)).1)
    (fun x => (positive E o (ref x)).2) h
  exact necessary E o b

theorem existence_iff [Fintype V] (reach : Reaches E o) :
    (∃ b, Laws E b) ↔ Consistent E o := by
  constructor
  · rintro ⟨b,h⟩
    exact necessary E o ((laws_iff E b).mp h)
  · intro h
    choose a d r using reach
    obtain ⟨b,p⟩ := build E a d (fun x => (positive E o (r x)).1)
      (fun x => (positive E o (r x)).2) ((finite_test E o a d r).mp h)
    exact ⟨b,(laws_iff E b).mpr p⟩

/-- At a common total size the same factor fixes the unordered split. -/
theorem same_total (s t : Split) (size : s.i + s.k = t.i + t.k)
    (eq : up s * down t = up t * down s) :
    (s.i = t.i ∧ s.k = t.k) ∨ (s.i = t.k ∧ s.k = t.i) := by
  have f (z : Split) : up z = down z + (z.i+z.k+1) := by unfold up down; ring
  rw [f s,f t,size,add_mul (down s),add_mul (down t),mul_comm (down s)] at eq
  have same : down t = down s :=
    Nat.mul_left_cancel (Nat.succ_pos _) (Nat.add_left_cancel eq)
  unfold down at same
  have es : (s.i : ℤ) + s.k = t.i + (t.k : ℤ) := by exact_mod_cast size
  have ep : (t.i : ℤ) * t.k = (s.i : ℤ) * s.k := by exact_mod_cast same
  have z : ((s.i : ℤ) - t.i) * ((s.i : ℤ) - t.k) = 0 := by
    rw [show ((s.i : ℤ) - t.i) * ((s.i : ℤ) - t.k) =
      (s.i : ℤ) * s.i - s.i * ((t.i : ℤ) + t.k) + (t.i : ℤ) * t.k by ring,← es,ep]
    ring
  rcases mul_eq_zero.mp z with h|h
  · left; omega
  · right; omega

def diag (n : ℕ) : Split := ⟨n+1,n+1,by omega,by omega⟩
inductive Triangle (m n : Split) : Fin 3 → Split → Fin 3 → Prop
  | direct : Triangle m n 0 (diag 0) 2
  | first : Triangle m n 0 m 1
  | second : Triangle m n 1 n 2

def squareCounts (j : Fin 3) := (j.val + 2)^2

theorem agreement : Laws (Triangle (diag 1) (diag 2)) squareCounts := by
  apply (laws_iff _ _).mpr
  constructor
  · intro x; unfold squareCounts; positivity
  · intro x s y e
    cases e <;> decide

theorem conflict : ¬ ∃ b, Laws (Triangle (diag 0) (diag 0)) b := by
  rintro ⟨b,h⟩
  have q := (laws_iff _ _).mp h
  have p := q.1 0
  have a := q.2 _ _ _ .direct
  have c := q.2 _ _ _ .first
  have d := q.2 _ _ _ .second
  norm_num [diag,down,up] at a c d
  omega

theorem different_sizes :
    up ⟨1,8,by decide,by decide⟩ * down (diag 1) =
    up (diag 1) * down ⟨1,8,by decide,by decide⟩ := by decide

end R2D.PartI.BackgroundRoutes
