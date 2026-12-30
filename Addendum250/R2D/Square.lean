import Std

/-!
# R²D Addendum 250. A four-position comparison with two opposite pairs

The permission rule singles out the partition into opposite pairs. First
classify *all* bijections preserving this partition. Then retain one signed
difference for each pair to obtain a faithful two-dimensional representation.
An arithmetic interpretation requires a separate assignment of those
permutations to primes. No interpretation of a finite field is assumed here.
-/

namespace R2D.Square

abbrev Pos := Fin 4
abbrev Code := Pos × Bool

/-- An offset and a choice of slope. True denotes slope −1. -/
def act (g : Code) (x : Pos) : Pos := g.1 + (if g.2 then 3 else 1) * x

def pair (x : Pos) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

def onPair (g : Code) (j : Fin 2) : Fin 2 := pair g.1 + j

def slope (g : Code) : Int := if g.2 then -1 else 1

def E : Code := (0,false)
def R : Code := (1,false)
def H : Code := (2,false)
def L : Code := (3,false)
def S : Code := (0,true)

/-- Left after right. -/
def comp (g h : Code) : Code := (act g h.1, g.2 ^^ h.2)

def inverse (g : Code) : Code := if g.2 then g else (3 * g.1, false)

/-- The abstract permission test does not presuppose the affine formula. -/
def Permitted (f : Pos → Pos) : Prop :=
  (∀ x y, f x = f y → x = y) ∧
  (∀ x y, pair x = pair y ↔ pair (f x) = pair (f y))

/- Kernel-reduced finite tests over positions and codes. -/
private def checkAll : (n : Nat) → (P : Fin n → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue fun i => Fin.elim0 i
  | n+1, P, d =>
    letI : Decidable (P 0) := d 0
    letI : Decidable (∀ i : Fin n, P i.succ) := checkAll n (fun i => P i.succ) (fun i => d i.succ)
    decidable_of_iff' _ Fin.forall_fin_succ

private def checkAny : (n : Nat) → (P : Fin n → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∃ i, P i)
  | 0, _, _ => isFalse fun ⟨i,_⟩ => Fin.elim0 i
  | n+1, P, d =>
    letI : Decidable (P 0) := d 0
    letI : Decidable (∃ i : Fin n, P i.succ) := checkAny n (fun i => P i.succ) (fun i => d i.succ)
    decidable_of_iff' _ Fin.exists_fin_succ

local instance finiteAll {n : Nat} (P : Fin n → Prop) [d : DecidablePred P] :
    Decidable (∀ x, P x) := checkAll n P d
local instance finiteAny {n : Nat} (P : Fin n → Prop) [d : DecidablePred P] :
    Decidable (∃ x, P x) := checkAny n P d
local instance allCode (P : Fin 4 × Bool → Prop) [DecidablePred P] :
    Decidable (∀ x, P x) := decidable_of_iff' _ Prod.forall
local instance anyCode (P : Fin 4 × Bool → Prop) [DecidablePred P] :
    Decidable (∃ x, P x) := decidable_of_iff' _ Prod.exists


theorem act_comp (g h : Code) (x : Pos) : act (comp g h) x = act g (act h x) := by
  revert g h x; decide

theorem identity_action (x : Pos) : act E x = x := by
  revert x; decide

theorem act_injective (g h : Code) : act g = act h → g = h := by
  have test : ∀ a b : Code, act a 0 = act b 0 → act a 1 = act b 1 → a = b := by decide
  exact fun eq => test g h (congrFun eq 0) (congrFun eq 1)

theorem comp_assoc (g h k : Code) : comp (comp g h) k = comp g (comp h k) := by
  apply act_injective
  funext x
  simp only [act_comp]

theorem comp_identity (g : Code) : comp g E = g ∧ comp E g = g := by
  revert g; decide

theorem comp_inverse (g : Code) : comp g (inverse g) = E ∧ comp (inverse g) g = E := by
  revert g; decide

theorem action_surjective (g : Code) (y : Pos) : ∃ x, act g x = y := by
  exact ⟨act (inverse g) y, by rw [← act_comp, (comp_inverse g).1, identity_action]⟩

theorem pair_action (g : Code) (x : Pos) : pair (act g x) = onPair g (pair x) := by
  revert g x; decide

theorem permitted_action (g : Code) : Permitted (act g) := by
  unfold Permitted; revert g; decide

/-- The opposite partner is forced by injectivity and preservation of pairs. -/
theorem preserve_opposites {f : Pos → Pos} (hf : Permitted f) (x : Pos) :
    f (x + 2) = f x + 2 := by
  have flip : ∀ u v : Pos, pair u = pair v → u ≠ v → v = u + 2 := by decide
  have hp : ∀ u : Pos, pair u = pair (u + 2) := by decide
  have hn : ∀ u : Pos, u ≠ u + 2 := by decide
  exact flip _ _ ((hf.2 x _).mp (hp x)) (fun h => hn x (hf.1 _ _ h))

theorem permitted_iff (f : Pos → Pos) : Permitted f ↔ ∃ g : Code, f = act g := by
  constructor
  · intro hf
    have coordinates : ∀ a b : Pos, pair a ≠ pair b →
        ∃ g : Code, act g 0 = a ∧ act g 1 = b := by decide
    obtain ⟨g,h0,h1⟩ := coordinates (f 0) (f 1)
      (fun h => (by decide : pair 0 ≠ pair 1) ((hf.2 0 1).mpr h))
    refine ⟨g, ?_⟩
    have h2 : f (0+2) = act g (0+2) := by
      rw [preserve_opposites hf, preserve_opposites (permitted_action g), h0]
    have h3 : f (1+2) = act g (1+2) := by
      rw [preserve_opposites hf, preserve_opposites (permitted_action g), h1]
    funext x
    have four : ∀ i : Pos, i = 0 ∨ i = 1 ∨ i = 0+2 ∨ i = 1+2 := by decide
    rcases four x with rfl|rfl|rfl|rfl
    · exact h0.symm
    · exact h1.symm
    · exact h2
    · exact h3
  · rintro ⟨g,rfl⟩
    exact permitted_action g

def codes : List Code :=
  [E, R, H, L, (0,true), (1,true), (2,true), (3,true)]

theorem eight_codes :
    codes.length = 8 ∧ codes.Nodup ∧ ∀ g : Code, g ∈ codes := by decide

theorem square_relations :
    comp R R = H ∧ comp H H = E ∧ comp S S = E ∧ comp R L = E ∧
    comp L R = E ∧ comp (comp S R) S = L ∧ R ≠ L ∧ H ≠ E := by decide

theorem generated (g : Code) :
    g = E ∨ g = R ∨ g = H ∨ g = L ∨ g = S ∨
    g = comp R S ∨ g = comp H S ∨ g = comp L S := by
  revert g; decide

/-! ## A scalar map into any commutative multiplication loses a distinction. -/

theorem scalar_obstruction {K : Type} (mul : K → K → K)
    (comm : ∀ x y, mul x y = mul y x)
    (h : Code → K) (hm : ∀ x y, h (comp x y) = mul (h x) (h y)) :
    h R = h L ∧ h E = h H := by
  have a : h (comp R S) = h (comp S R) := by rw [hm, hm, comm]
  have b : h R = h L := by
    change h (comp (comp R S) S) = h (comp (comp S R) S)
    rw [hm, a, ← hm]
  refine ⟨b,?_⟩
  change h (comp R L) = h (comp R R)
  rw [hm, hm, b]

theorem no_faithful_scalar {K : Type} (mul : K → K → K)
    (comm : ∀ x y, mul x y = mul y x)
    (h : Code → K) (hm : ∀ x y, h (comp x y) = mul (h x) (h y)) :
    ¬ (∀ x y, h x = h y → x = y) :=
  fun inj => (by decide : R ≠ L) (inj R L (scalar_obstruction mul comm h hm).1)


/-! ## Two oriented differences -/

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def tr (M : Mat) : Int := M.a + M.d

def det (M : Mat) : Int := M.a*M.d - M.b*M.c

def mmul (A B : Mat) : Mat :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d,
   A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩

def applyMat (A : Mat) (v : Int × Int) : Int × Int :=
  (A.a*v.1 + A.b*v.2, A.c*v.1 + A.d*v.2)

def negMat (A : Mat) : Mat := ⟨-A.a,-A.b,-A.c,-A.d⟩

/-- Opposite positions give opposite orientations of the same pair. -/
def oriented (x : Pos) : Int × Int :=
  match x.val with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

theorem opposite_orientation (x : Pos) :
    oriented (x+2) = (-(oriented x).1, -(oriented x).2) := by
  revert x; decide

/-- Columns are the transported positive orientations. -/
def matrix (g : Code) : Mat :=
  let u := oriented (act g 0)
  let v := oriented (act g 1)
  ⟨u.1,v.1,u.2,v.2⟩

theorem generators :
    matrix E = ⟨1,0,0,1⟩ ∧ matrix R = ⟨0,-1,1,0⟩ ∧
    matrix S = ⟨1,0,0,-1⟩ ∧ matrix H = ⟨-1,0,0,-1⟩ := by decide

theorem transports (g : Code) (x : Pos) :
    applyMat (matrix g) (oriented x) = oriented (act g x) := by
  revert g x; decide

theorem matrix_comp (g h : Code) :
    matrix (comp g h) = mmul (matrix g) (matrix h) := by
  revert g h; decide

theorem matrix_injective (g h : Code) : matrix g = matrix h → g = h := by
  revert g h; decide

/-- Any line stable under both generators would have a nonzero vector
    with eigenvalues a and b. The first two equations encode R(x,y)=a(x,y),
    the last two S(x,y)=b(x,y). This proof uses only the stated fragment of
    field arithmetic, valid in particular in characteristic zero. -/
theorem no_common_eigenvector {K : Type} [Mul K] [Neg K] [Zero K] [OfNat K 1]
    (mul_zero : ∀ t : K, t * 0 = 0) (one_mul : ∀ t : K, 1 * t = t)
    (cancel : ∀ a b x : K, x ≠ 0 → a * x = b * x → a = b)
    (neg_zero : ∀ t : K, -t = 0 → t = 0)
    (no_two_torsion : ∀ t : K, t = -t → t = 0)
    (x y a b : K) (rx : a*x = -y) (ry : a*y = x)
    (sx : b*x = x) (sy : b*y = -y) : x = 0 ∧ y = 0 := by
  by_cases h : x = 0
  · exact ⟨h,neg_zero y (rx.symm.trans (by rw [h, mul_zero]))⟩
  · have bh := cancel b 1 x h (sx.trans (one_mul x).symm)
    have hy := no_two_torsion y ((one_mul y).symm.trans (bh ▸ sy : 1*y = -y))
    exact ⟨ry.symm.trans (by rw [hy, mul_zero]),hy⟩

/-! ## Trace and determinant -/

def fixedPositions (g : Code) : Nat :=
  ([0,1,2,3] : List Pos).countP (fun x => act g x == x)

def fixedPairs (g : Code) : Nat :=
  ([0,1] : List (Fin 2)).countP (fun j => onPair g j == j)

theorem trace_difference (g : Code) :
    tr (matrix g) = (fixedPositions g : Int) - (fixedPairs g : Int) := by
  revert g; decide

theorem determinant_slope (g : Code) : det (matrix g) = slope g := by
  revert g; decide

theorem half_turn_twist (g : Code) :
    matrix (comp H g) = negMat (matrix g) ∧
    tr (matrix (comp H g)) = -tr (matrix g) ∧
    det (matrix (comp H g)) = det (matrix g) ∧
    onPair (comp H g) = onPair g := by
  have h : ∀ a : Code, matrix (comp H a) = negMat (matrix a) ∧
      tr (matrix (comp H a)) = -tr (matrix a) ∧
      det (matrix (comp H a)) = det (matrix a) ∧
      ∀ i, onPair (comp H a) i = onPair a i := by decide
  obtain ⟨m,t,d,p⟩ := h g
  exact ⟨m,t,d,funext p⟩

/-- The sign convention uses the residue of an odd exponent. -/
def affine (p : Nat) (b : Pos) : Code := (b, p % 4 == 3)

theorem act_affine (p : Nat) (b x : Pos) (hp : p % 2 = 1) :
    (act (affine p b) x).val = (b.val + p * x.val) % 4 := by
  have ha : ∀ k u v : Pos, k.val % 2 = 1 →
      (act (affine k.val u) v).val = (u.val + k.val * v.val) % 4 := by decide
  let k : Pos := ⟨p%4, Nat.mod_lt _ (by decide)⟩
  have hk : k.val = p%4 := rfl
  have eq : affine p b = affine k.val b := by simp [affine, hk]
  rw [eq, ha k b x (by rw [hk]; omega), hk]
  rw [← Nat.add_mod_mod, ← Nat.add_mod_mod b.val (p * x.val),
      Nat.mod_mul_mod]

theorem determinant_affine (p : Nat) (b : Pos) (hp : p % 2 = 1) :
    det (matrix (affine p b)) = if p % 4 = 1 then 1 else -1 := by
  rw [determinant_slope]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> simp [affine, slope, h]

/-! ## What a reading of the characteristic polynomial can recover -/

/-- Renaming by another permitted operation transports the whole action. -/
def relabel (h g : Code) : Code := comp (comp h g) (inverse h)

theorem relabel_invariants (h g : Code) :
    tr (matrix (relabel h g)) = tr (matrix g) ∧
    det (matrix (relabel h g)) = det (matrix g) ∧
    fixedPairs (relabel h g) = fixedPairs g := by
  revert h g; decide

/-- The two types of reflection have identical characteristic polynomials.
    A separate reading of fixed pairs detects the difference. -/
theorem distinct_reflections :
    tr (matrix S) = tr (matrix (comp R S)) ∧
    det (matrix S) = det (matrix (comp R S)) ∧
    fixedPairs S ≠ fixedPairs (comp R S) ∧
    ¬ ∃ h : Code, relabel h S = comp R S := by decide

theorem matching_up_to_relabel (f g : Code) :
    (∃ h : Code, relabel h f = g) ↔
      tr (matrix f) = tr (matrix g) ∧
      det (matrix f) = det (matrix g) ∧ fixedPairs f = fixedPairs g := by
  revert f g; decide

end R2D.Square
