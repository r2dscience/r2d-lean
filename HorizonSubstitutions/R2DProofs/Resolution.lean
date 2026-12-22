import R2DProofs.Relative

/-!
# Relative resolution under recursive replacement

The comparison is anchored at zero, as in Horizons. A distinction of s
places in a total span L has relative size s/L. Every inequality below
is on natural counts, with no physical calibration. All hierarchy depths
are finite. Quantification over depth tests a proposed uniform bound.

An enclosing rule is specified on complete peer tuples. Evaluation from
the two child labels is a theorem about that rule. It supplies no causal
direction from the children to the enclosing occurrence.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Resolution
open R2D.PartI R2D.PartI.Carry R2D.Proofs.Horizons Filter

variable {Y : Type}

/-- A single finite B works across the whole family of admitted spans.
The test concerns distinguishability from zero, not the spacing between
every two sorted labels. -/
def Bounded (q : ℕ → ℕ → Y) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ L s : ℕ, 0 < s → s ≤ L → q L 0 ≠ q L s → L ≤ B*s

theorem finite_instance (q : ℕ → ℕ → Y) (M : ℕ) :
    ∀ L s : ℕ, L ≤ M → 0 < s → s ≤ L → q L 0 ≠ q L s → L ≤ M*s := by
  intro L s h hs _ _
  exact h.trans (by simpa using Nat.mul_le_mul_left M hs)

/-- If a positive offset is unresolved then every smaller relative offset
is also unresolved. This is an additional condition across comparisons. -/
def Ordered (q : ℕ → ℕ → Y) : Prop :=
  ∀ L s K t : ℕ, 0 < s → s ≤ L → 0 < t → t ≤ K →
    t*L ≤ s*K → q L 0 = q L s → q K 0 = q K t

/-- A single positive member of the zero class suffices under this order.
The converse uses the availability of arbitrarily large finite spans. -/
theorem blind_iff (q : ℕ → ℕ → Y) (h : Ordered q) :
    Bounded q ↔ ∃ L s : ℕ, 0 < s ∧ s ≤ L ∧ q L 0 = q L s := by
  constructor
  · rintro ⟨B,_,bound⟩
    refine ⟨B+1,1,by decide,by omega,?_⟩
    by_contra ne
    have := bound (B+1) 1 (by decide) (by omega) ne
    omega
  · rintro ⟨L,s,hs,hl,e⟩
    refine ⟨L,hs.trans_le hl,?_⟩
    intro K t ht hk ne
    by_contra! bad
    have small : t*L ≤ s*K := by
      rw [mul_comm t]
      exact bad.le.trans (by simpa using Nat.mul_le_mul_right K hs)
    exact ne (h L s K t hs hl ht hk small e)

/-- Successive applications of a readable increment have different
readings for as long as they stay in range. This excludes saturation
and periodic identification along that particular progression. -/
def Repeatable (q : ℕ → ℕ → Y) : Prop :=
  ∀ L s : ℕ, 0 < s → s ≤ L → q L 0 ≠ q L s →
    ∀ i j : ℕ, i*s ≤ L → j*s ≤ L → q L (i*s) = q L (j*s) → i = j

/-- The capacity is a bound on attained positions. Y itself can be infinite. -/
theorem ruler (q : ℕ → ℕ → Y) (r : Repeatable q) (M : ℕ)
    (capacity : ∀ L, ∃ encode : Y → Fin M,
      ∀ i j, i ≤ L → j ≤ L → encode (q L i) = encode (q L j) → q L i = q L j)
    (L s : ℕ) (hs : 0 < s) (hl : s ≤ L) (ne : q L 0 ≠ q L s) :
    L < M*s := by
  by_contra! h
  obtain ⟨enc,he⟩ := capacity L
  have inRange (i : Fin (M+1)) : i.val*s ≤ L :=
    (Nat.mul_le_mul_right s (Nat.le_of_lt_succ i.isLt)).trans h
  let f : Fin (M+1) → Fin M := fun i => enc (q L (i.val*s))
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (r L s hs hl ne _ _ (inRange i) (inRange j)
      (he _ _ (inRange i) (inRange j) e))
  have hcard := Fintype.card_le_of_injective f inj
  simp at hcard

theorem ruler_bound [Fintype Y] [Nonempty Y] (q : ℕ → ℕ → Y) (r : Repeatable q) :
    Bounded q :=
  ⟨Fintype.card Y, Fintype.card_pos,fun L s hs hl ne =>
    (ruler q r _ (fun _ => ⟨Fintype.equivFin Y,fun _ _ _ _ h =>
      (Fintype.equivFin Y).injective h⟩) L s hs hl ne).le⟩

/-! ## Two exact recursive classifications on the very same configurations -/

inductive Rule where
  | someMarked | allMarked
  deriving DecidableEq

def cut : Rule → ℕ → ℕ
  | .someMarked, _ => 1
  | .allMarked, L => L

def read (r : Rule) (L s : ℕ) := decide (cut r L ≤ s)

def merge : Rule → Bool → Bool → Bool
  | .someMarked, a, b => a || b
  | .allMarked, a, b => a && b

theorem symmetry (r : Rule) (a b : Bool) : merge r a b = merge r b a := by
  cases r <;> cases a <;> cases b <;> rfl

theorem associative (r : Rule) (a b c : Bool) :
    merge r (merge r a b) c = merge r a (merge r b c) := by
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- Exact substitution in every pair of finite blocks. -/
theorem substitution (r : Rule) (L s K t : ℕ) (a : s ≤ L) (b : t ≤ K) :
    read r (L+K) (s+t) = merge r (read r L s) (read r K t) := by
  cases r <;> apply Bool.eq_iff_iff.mpr <;> simp [read,cut,merge] <;> omega

def classify (r : Rule) (w : List Bool) := read r w.length (w.count true)

theorem exact_join (r : Rule) (u v : List Bool) :
    classify r (u ++ v) = merge r (classify r u) (classify r v) := by
  simp only [classify,List.length_append,List.count_append]
  exact substitution r _ _ _ _ (List.count_le_length ..) (List.count_le_length ..)

/-- The parent classification acts on the two child occurrences. -/
def family (r : Rule) : Family Bool Bool (fun _ => Bool) :=
  fun e w => merge r (w false) (w true) = e

def pair (a b : Bool) (i : Bool) := if i then b else a

theorem admitted (r : Rule) (u v : List Bool) :
    family r (classify r (u++v)) (pair (classify r u) (classify r v)) :=
  (exact_join r u v).symm

/-- Loss of a marked peer's identity is real in both families. The two
opposite arrangements are admitted for the same enclosing occurrence. -/
theorem source_lost (r : Rule) :
    ¬ Determines (kappa (D := family r)) Reading.peerEntry := by
  let e := merge r true false
  have a : family r e (pair true false) := rfl
  have b : family r e (pair false true) := symmetry r _ _
  exact no_path_on_attained (representative a false) (representative b true)
    (by intro h; exact Bool.false_ne_true (congrArg Sigma.fst h))

theorem actual_loss (r : Rule) :
    ¬ Determines (fun p : Bool × Bool => merge r p.1 p.2) Prod.fst := by
  intro h
  exact (Ne.symm Bool.false_ne_true) ((determines_iff _ _).mp h (true,false) (false,true)
    (symmetry r _ _))

/-- Neither the selected slot nor its position enters the answer. -/
theorem one_anywhere (u v : List Bool) (hu : u.count true = 0) (hv : v.count true = 0) :
    classify .someMarked (u ++ [true] ++ v) = true ∧
    classify .someMarked (u ++ [false] ++ v) = false := by
  simp [classify,read,cut,List.count_append,hu,hv]

theorem some_ordered : Ordered (read .someMarked) := by
  intro L s K t hs _ _ _ _ h
  simp [read,cut,hs.ne'] at h

theorem all_ordered : Ordered (read .allMarked) := by
  intro L s K t hs hl ht hk ratio e
  have a : s < L := by
    by_contra! h
    have p : 0 < L := hs.trans_le hl
    simp [read,cut,p.ne',h] at e
  have b : t < K := by
    by_contra hn
    have z : K*L ≤ s*K := (Nat.mul_le_mul_right L (le_of_not_gt hn)).trans ratio
    rw [mul_comm K] at z
    exact (not_le.mpr a) (Nat.le_of_mul_le_mul_right z (ht.trans_le hk))
  simp [read,cut,(ht.trans_le hk).ne',not_le.mpr b]

theorem some_unbounded : ¬ Bounded (read .someMarked) := by
  rw [blind_iff _ some_ordered]
  rintro ⟨L,s,hs,_,h⟩
  simp [read,cut,hs.ne'] at h

theorem all_bounded : Bounded (read .allMarked) := by
  refine ⟨1,by decide,?_⟩
  intro L s hs hl ne
  by_contra! h
  have z : s < L := by omega
  exact ne (by simp [read,cut,(hs.trans_le hl).ne',not_le.mpr z])

theorem some_saturates : ¬ Repeatable (read .someMarked) := by
  intro h
  have a := h 2 1 (by decide) (by decide) (by decide) 1 2 (by decide) (by decide) (by decide)
  omega

/-- Only finite depths are required to defeat a proposed uniform ceiling. -/
theorem every_budget_fails (B : ℕ) :
    ∃ n : ℕ, B * 1 < wide n ∧ read .someMarked (wide n) 0 ≠ read .someMarked (wide n) 1 := by
  obtain ⟨n,hn⟩ := (Relative.growth wide unit (fun n => by unfold wide; positivity)
    (fun _ => by exact Nat.zero_lt_one)).mp (by
      have e : Relative.contrast wide unit = H 2 1 := by
        funext n
        rw [common_counts 2 1 (by decide) (by decide)]
        simp [Relative.contrast,wide,unit]
      rw [e]
      exact positive) (B+1) (by omega) |>.exists
  change (B+1) * 1 < wide n at hn
  exact ⟨n,by omega,by simp [read,cut]⟩


/-- No threshold formula is needed for this equivalence. A uniform bound
is precisely what guarantees eventual loss of the smaller zero-based
distinction along *every* family whose relative imbalance diverges.
An actual horizon additionally requires the larger distinction to survive. -/
theorem loss_iff (q : ℕ → ℕ → Y) :
    Bounded q ↔ ∀ D R : ℕ → ℕ, (∀ n, 0 < D n) → (∀ n, 0 < R n) →
      Tendsto (Relative.contrast D R) atTop atTop →
      ∀ᶠ n in atTop, q (D n) 0 = q (D n) (R n) := by
  constructor
  · rintro ⟨B,b,h⟩ D R d r t
    refine ((Relative.growth D R d r).mp t B b).mono ?_
    intro n large
    have le : R n ≤ B * R n := by simpa using Nat.mul_le_mul_right (R n) b
    by_contra bad
    exact not_le.mpr large (h _ _ (r n) (le.trans large.le) bad)
  · intro all
    by_contra bad
    unfold Bounded at bad
    push_neg at bad
    have pick (n : ℕ) := bad (n+1) (by omega)
    choose D R r le ne gt using pick
    have d (n : ℕ) := (r n).trans_le (le n)
    have grows : Tendsto (Relative.contrast D R) atTop atTop := by
      apply (Relative.growth D R d r).mpr
      intro B _
      exact (eventually_ge_atTop B).mono fun n hn =>
        lt_of_le_of_lt (Nat.mul_le_mul_right (R n) (Nat.le_succ_of_le hn)) (gt n)
    obtain ⟨n,e⟩ := (all D R d r grows).exists
    exact ne n e

/-- On the same two binary coordinates, a recursive test at each stage
generates exactly the equivalence classes of the previous comparison
model. The first axis has span 2^n and the second has span 1. -/
def stage (r : Rule) (n : ℕ) (x : Record) : Record :=
  (read r (wide n) (offset (wide n) x.1),read r (wide n) (offset 1 x.2))

theorem same_tests (r : Rule) (n : ℕ) (x y : Record) :
    stage r n x = stage r n y ↔
      tests (wide n) 1 (cut r (wide n)) x = tests (wide n) 1 (cut r (wide n)) y := by
  have pos : 0 < cut r (wide n) := by
    cases r <;> simp [cut,wide]
  rw [all_tests _ _ _ pos]
  have axis (s : ℕ) (a b : Bool) :
      read r (wide n) (offset s a) = read r (wide n) (offset s b) ↔
      (cut r (wide n) ≤ s → a = b) := by
    cases a <;> cases b <;> simp [read,offset,pos.ne']
  simp only [stage,Prod.mk.injEq,axis]

def terminal (r : Rule) : Limits.Resolution Record (Set Record) Bool Bool :=
  ⟨fun x => {y | ∀ᶠ n in atTop, stage r n x = stage r n y},Prod.fst,Prod.snd⟩

theorem terminal_eq (r : Rule) :
    terminal r = limitRead wide unit (fun n => cut r (wide n)) := by
  have e (x y : Record) :
      (∀ᶠ n in atTop, stage r n x = stage r n y) ↔
      ∀ᶠ n in atTop, tests (wide n) (unit n) (cut r (wide n)) x =
        tests (wide n) (unit n) (cut r (wide n)) y :=
    ⟨fun h => h.mono (fun n a => (same_tests r n x y).mp a),
     fun h => h.mono (fun n a => (same_tests r n x y).mpr a)⟩
  unfold terminal limitRead
  congr 1
  funext x
  exact Set.ext (e x)

/-- Both parents lose the source, with identical count imbalance.
Their consequences for the two required distinctions differ. -/
theorem opposite_outcomes :
    (∀ r, ¬ Determines (kappa (D := family r)) Reading.peerEntry) ∧
    Tendsto (H 2 1) atTop atTop ∧
    Function.Injective (terminal .someMarked).label ∧
    (terminal .allMarked).distinctionHorizon (H 2 1) := by
  rw [terminal_eq, terminal_eq]
  exact ⟨source_lost,positive,control wide unit (fun n => by unfold wide; positivity)
    (fun _ => by exact Nat.zero_lt_one),gravitational⟩

end R2D.Proofs.Resolution
