import Std

/-! Enclosing multiplicity and the absolute shtuka.
    This module is independent of the external proposal.  It proves the finite
    argument for every action satisfying the stated chart and rank interfaces. -/

namespace R2D.Addendum258

section Arithmetic

def high (b t x : Nat) := x / b^t
def low (b t x : Nat) := x % b^t

theorem reassemble (b t x : Nat) : low b t x + b^t * high b t x = x :=
  Nat.mod_add_div _ _

theorem split_block {b t r : Nat} (q : Nat) (hr : r < b^t) :
    low b t (r + b^t*q) = r ∧ high b t (r + b^t*q) = q := by
  have hp : 0 < b^t := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  simp only [low, high, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add, and_self]

theorem digit_box {b n t x : Nat} (hb : 0 < b) (ht : t ≤ n) (hx : x < b^n) :
    low b t x < b^t ∧ high b t x < b^(n-t) := by
  have hp : 0 < b^t := Nat.pow_pos hb
  refine ⟨Nat.mod_lt _ hp, (Nat.div_lt_iff_lt_mul hp).mpr ?_⟩
  rwa [← Nat.pow_add, Nat.sub_add_cancel ht]

theorem assemble_bound {b n t r q : Nat} (ht : t ≤ n) (hr : r < b^t) (hq : q < b^(n-t)) :
    r + b^t * q < b^n := by
  calc
    _ < b^t + b^t*q := Nat.add_lt_add_right hr _
    _ = b^t*(q+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ b^t * b^(n-t) := Nat.mul_le_mul_left _ hq
    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le ht]

theorem next_class (b t x : Nat) :
    high b (t+1) x = high b t x / b := by
  simp only [high, Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem saturated {b n t x : Nat} (hb : 0 < b) (ht : n ≤ t) (hx : x < b^n) :
    high b t x = 0 ∧ low b t x = x := by
  have h := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right hb ht)
  exact ⟨Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h⟩

/-- The four binary addresses. The two laws differ although the projections agree. -/
def carrySum (x y : Nat) := (x+y)%4
def bitSum (x y : Nat) := ((x%2+y%2)%2) + 2*((x/2+y/2)%2)
theorem one_plus_one : carrySum 1 1 = 2 ∧ bitSum 1 1 = 0 := by decide

end Arithmetic

section Chart

variable {X I J F : Type}

/-- The three coefficient ranges for weights (-1, 0). -/
inductive Range | both | upper | neither

def keeps (q : X → I) (r : X → J) (a : Range) (x y : X) : Prop :=
  match a with
  | .both => r x = r y ∧ q x = q y
  | .upper => q x = q y
  | .neither => True

def Separates (q : X → I) (r : X → J) :=
  ∀ x y, r x = r y → q x = q y → x = y

theorem threshold_independence {q q' : X → I} {r r' : X → J}
    (h : Separates q r) (h' : Separates q' r')
    (e : ∀ x y, q x = q y ↔ q' x = q' y) :
    ∀ a x y, keeps q r a x y ↔ keeps q' r' a x y := by
  intro a x y
  cases a with
  | both =>
    constructor
    · rintro ⟨hr,hq⟩
      cases h x y hr hq
      exact ⟨rfl,rfl⟩
    · rintro ⟨hr,hq⟩
      cases h' x y hr hq
      exact ⟨rfl,rfl⟩
  | upper => exact e x y
  | neither => exact Iff.rfl

def Perm (p : X → X) := ∃ g : X → X, (∀ z, g (p z) = z) ∧ (∀ z, p (g z) = z)

theorem inj {p : X → X} (h : Perm p) {a b : X} (e : p a = p b) : a = b := by
  obtain ⟨g,gp,_⟩ := h
  simpa only [gp] using congrArg g e

theorem compose {f g : X → X} (hf : Perm f) (hg : Perm g) : Perm (f ∘ g) := by
  obtain ⟨a,af,fa⟩ := hf
  obtain ⟨b,bg,gb⟩ := hg
  exact ⟨b ∘ a, by simp [Function.comp_apply,af,bg], by simp [Function.comp_apply,fa,gb]⟩

/-- Relabeling laws on one fixed finite domain. -/
structure Action (X F : Type) where
  move : (X → X) → F → F
  unit : ∀ z, move id z = z
  mul : ∀ f g, Perm f → Perm g → ∀ z, move (f ∘ g) z = move f (move g z)

/-- A chart for each relabeling of a product. Its coordinates are read by
pullback. Using the inverse action instead of the action is immaterial for swaps. -/
structure ProductChart (I J F : Type) extends Action (I × J) F where
  flag : F
  congr : ∀ p : I × J → I × J, Perm p →
    (∀ a x y, keeps Prod.fst Prod.snd a x y ↔
      keeps (Prod.fst ∘ p) (Prod.snd ∘ p) a x y) → move p flag = flag

theorem row_stable (A : ProductChart I J F) {p : I × J → I × J} (hp : Perm p)
    (e : ∀ x y, x.1 = y.1 ↔ (p x).1 = (p y).1) : A.move p A.flag = A.flag := by
  refine A.congr p hp (threshold_independence ?_ ?_ e)
  · exact fun _ _ h k => Prod.ext k h
  · exact fun _ _ h k => inj hp (Prod.ext k h)

variable [DecidableEq X]

def swap (x y z : X) : X := if z = x then y else if z = y then x else z

@[simp] theorem swap_left (x y : X) : swap x y x = y := by simp [swap]
@[simp] theorem swap_right (x y : X) : swap x y y = x := by
  by_cases h : y = x <;> simp [swap,h]

theorem swap_other {x y z : X} (hx : z ≠ x) (hy : z ≠ y) : swap x y z = z := by
  simp [swap,hx,hy]

@[simp] theorem twice (x y z : X) : swap x y (swap x y z) = z := by
  by_cases hx : z = x
  · subst z; simp
  by_cases hy : z = y
  · subst z; simp
  rw [swap_other hx hy, swap_other hx hy]

theorem perm_swap (x y : X) : Perm (swap x y) :=
  ⟨swap x y,twice x y,twice x y⟩

theorem intertwine {p : X → X} (hp : Perm p) (x y : X) :
    p ∘ swap x y = swap (p x) (p y) ∘ p := by
  funext z
  by_cases hx : z = x
  · subst z; simp
  by_cases hy : z = y
  · subst z; simp
  simp only [Function.comp_apply,swap_other hx hy,
    swap_other (fun h : p z = p x => hx (inj hp h)) (fun h : p z = p y => hy (inj hp h))]

theorem transport (A : Action X F) {z : F} {p : X → X} (hp : Perm p)
    (hm : A.move p z = z) {x y : X} (hs : A.move (swap x y) z = z) :
    A.move (swap (p x) (p y)) z = z := by
  have h := congrArg (fun f => A.move f z) (intertwine hp x y)
  change A.move (p ∘ swap x y) z = A.move (swap (p x) (p y) ∘ p) z at h
  rw [A.mul _ _ hp (perm_swap x y), A.mul _ _ (perm_swap _ _) hp, hs,hm] at h
  exact h.symm

/-- Induction on a list containing the support. No cardinality or group-generation axiom. -/
theorem generate (A : Action X F) (z : F) (hs : ∀ x y, A.move (swap x y) z = z)
    (xs : List X) (p : X → X) (hp : Perm p) (supp : ∀ x, x ∉ xs → p x = x) :
    A.move p z = z := by
  induction xs generalizing p with
  | nil =>
    have he : p = id := funext fun x => supp x (by simp)
    rw [he,A.unit]
  | cons a as ih =>
    let s := swap a (p a)
    have ps : Perm s := perm_swap _ _
    have h : A.move (s ∘ p) z = z := by
      apply ih _ (compose ps hp)
      intro x hx
      by_cases ha : x = a
      · subst x; exact swap_right _ _
      have fix := supp x (by simp [ha,hx])
      have ne : x ≠ p a := fun e => ha (inj hp (fix.trans e))
      change swap a (p a) (p x) = x
      rw [fix,swap_other ha ne]
    have undo : s ∘ (s ∘ p) = p := funext fun x => twice a (p a) (p x)
    calc
      A.move p z = A.move (s ∘ (s ∘ p)) z := congrArg (fun f => A.move f z) undo.symm
      _ = z := by rw [A.mul _ _ ps (compose ps hp),h]; exact hs _ _

end Chart
section Recovery
variable {I J F : Type} [DecidableEq I] [DecidableEq J]

def exchangeRows (a b : I) (x : I × J) := (swap a b x.1, x.2)

omit [DecidableEq J] in
theorem row_perm (a b : I) : Perm (exchangeRows (J:=J) a b) := by
  refine ⟨exchangeRows a b, ?_, ?_⟩ <;> intro x <;> simp [exchangeRows]

omit [DecidableEq J] in
theorem move_rows (A : ProductChart I J F) (a b : I) :
    A.move (exchangeRows a b) A.flag = A.flag := by
  apply row_stable _ (row_perm a b)
  intro x y
  exact ⟨congrArg (swap a b), inj (perm_swap a b)⟩

theorem same_row {x y : I × J} (e : x.1 = y.1) (z : I × J) :
    (swap x y z).1 = z.1 := by
  by_cases h : z = x
  · subst z; simpa using e.symm
  by_cases k : z = y
  · subst z; simpa using e
  rw [swap_other h k]

theorem internal (A : ProductChart I J F) {x y : I × J} (e : x.1 = y.1) :
    A.move (swap x y) A.flag = A.flag := by
  apply row_stable _ (perm_swap x y)
  intro v w
  rw [same_row e v,same_row e w]

omit [DecidableEq J] in
theorem align_rows (A : ProductChart I J F) (x y u v : I × J)
    (hxy : x.1 ≠ y.1) (huv : u.1 ≠ v.1) :
    ∃ p, Perm p ∧ A.move p A.flag = A.flag ∧ (p x).1 = u.1 ∧ (p y).1 = v.1 := by
  let g := exchangeRows (J:=J) x.1 u.1
  let f := exchangeRows (J:=J) (g y).1 v.1
  have g1 : (g x).1 = u.1 := swap_left _ _
  have g2 : u.1 ≠ (g y).1 := by
    intro e
    exact hxy (inj (perm_swap x.1 u.1) (g1.trans e))
  have pf : Perm f := row_perm _ _
  have pg : Perm g := row_perm _ _
  refine ⟨f ∘ g, compose pf pg, ?_, ?_, ?_⟩
  · have hg : A.move g A.flag = A.flag := move_rows A _ _
    rw [A.mul _ _ pf pg, hg]
    exact move_rows A _ _
  · change swap (g y).1 v.1 (g x).1 = u.1
    rw [g1,swap_other g2 huv]
  · exact swap_left _ _

theorem spread_cross (A : ProductChart I J F) {x y : I × J}
    (hxy : x.1 ≠ y.1) (fixed : A.move (swap x y) A.flag = A.flag)
    (u v : I × J) : A.move (swap u v) A.flag = A.flag := by
  by_cases huv : u.1 = v.1
  · exact internal A huv
  obtain ⟨p, hp, hm, e, d⟩ := align_rows A x y u v hxy huv
  have h₁ := transport A.toAction hp hm fixed
  have h₂ := transport A.toAction (perm_swap _ _) (internal A e) h₁
  have uy : (p y).1 ≠ u.1 := fun eq => huv (eq.symm.trans d)
  have yx : p y ≠ p x := fun eq => uy ((congrArg Prod.fst eq).trans e)
  have yu : p y ≠ u := fun eq => uy (congrArg Prod.fst eq)
  rw [swap_left,swap_other yx yu] at h₂
  have h₃ := transport A.toAction (perm_swap _ _) (internal A d) h₂
  have uv : u ≠ v := fun eq => huv (congrArg Prod.fst eq)
  rw [swap_other yu.symm uv,swap_left] at h₃
  exact h₃

/-- A single observable change suffices to recover every class. -/
theorem recovery (A : ProductChart I J F) (xs : List (I × J))
    (cover : ∀ x, x ∈ xs) {p : I × J → I × J} (hp : Perm p)
    (changed : A.move p A.flag ≠ A.flag) (x y : I × J) :
    x.1 = y.1 ↔ A.move (swap x y) A.flag = A.flag := by
  refine ⟨internal A, fun h => ?_⟩
  by_cases e : x.1 = y.1
  · exact e
  exact False.elim (changed (generate A.toAction _ (spread_cross A e h) xs p hp
    (fun a ha => False.elim (ha (cover a)))))

end Recovery

section Orbit
variable {I J F : Type} [DecidableEq I] [DecidableEq J]

/-- The entire stabilizer is determined by the row partition. -/
theorem stabilizer (A : ProductChart I J F)
    (xs : List (I × J)) (cover : ∀ x, x ∈ xs)
    {d : I × J → I × J} (hd : Perm d) (change : A.move d A.flag ≠ A.flag)
    {p : I × J → I × J} (hp : Perm p) :
    A.move p A.flag = A.flag ↔ ∀ x y, x.1 = y.1 ↔ (p x).1 = (p y).1 := by
  refine ⟨?_, row_stable A hp⟩
  intro fix x y
  have test := recovery A xs cover hd change
  constructor
  · intro e
    exact (test _ _).mpr (transport A.toAction hp fix ((test x y).mp e))
  · intro e
    obtain ⟨g,hg,hp'⟩ := hp
    have pg : Perm g := ⟨p,hp',hg⟩
    have pp : Perm p := ⟨g,hg,hp'⟩
    have inv : g ∘ p = id := funext hg
    have gf : A.move g A.flag = A.flag := by
      have c := A.mul _ _ pg pp A.flag
      rw [fix,inv,A.unit] at c
      exact c.symm
    have k := (test _ _).mpr (transport A.toAction pg gf ((test (p x) (p y)).mp e))
    simpa only [hg] using k

/-- Equality of two transported flags iff their transported classes agree.
We compare by placing the old coordinates of f into those of g via gInv. -/
theorem orbit_faithful (A : ProductChart I J F)
    (xs : List (I × J)) (cover : ∀ x, x ∈ xs)
    {d : I × J → I × J} (hd : Perm d) (change : A.move d A.flag ≠ A.flag)
    {f g gInv : I × J → I × J} (hf : Perm f)
    (left : ∀ x, gInv (g x) = x) (right : ∀ x, g (gInv x) = x) :
    A.move f A.flag = A.move g A.flag ↔
      ∀ x y, x.1 = y.1 ↔ (gInv (f x)).1 = (gInv (f y)).1 := by
  have hg : Perm g := ⟨gInv,left,right⟩
  have hi : Perm gInv := ⟨g,right,left⟩
  have a : gInv ∘ g = id := funext left
  have b : g ∘ (gInv ∘ f) = f := funext fun x => right (f x)
  have t := stabilizer A xs cover hd change (compose hi hf)
  constructor
  · intro e
    apply t.mp
    rw [A.mul _ _ hi hf,e,← A.mul _ _ hi hg,a,A.unit]
  · intro e
    have k := t.mpr e
    have c := A.mul _ _ hg (compose hi hf) A.flag
    rwa [b,k] at c

end Orbit

section Digits
variable {U V D F : Type}
abbrev Box (U V D : Type) := (U × D) × (V × D)

def flipDigit (x : Box U V D) : Box U V D :=
  ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem flip_perm : Perm (flipDigit (U:=U) (V:=V) (D:=D)) :=
  ⟨flipDigit, fun _ => rfl, fun _ => rfl⟩

/-- Only the strict loss of intersection rank at one cut is needed from analysis. -/
theorem digit_recovery [DecidableEq U] [DecidableEq V] [DecidableEq D]
    (A : ProductChart (U × D) (V × D) F)
    (xs : List (Box U V D)) (cover : ∀ x, x ∈ xs)
    {R : Type} (meetRank : F → F → R)
    (gap : meetRank A.flag (A.move flipDigit A.flag) ≠ meetRank A.flag A.flag)
    (x y : Box U V D) :
    x.1 = y.1 ↔ A.move (swap x y) A.flag = A.flag :=
  recovery A xs cover flip_perm (fun e => gap (congrArg (meetRank A.flag) e)) x y

/-- Minimal laws for the analytic witness in the digit chart. A,B are two
independent digit scores; Z is the sum over shared low digits. The strict
support input is positivity on one rectangle, not separation of the flags. -/
structure EventLaw (Ω R : Type) [LT R] [LE R] [Add R] [Zero R] where
  mass : (Ω → Prop) → R
  positive_subset : ∀ U V : Ω → Prop, (∀ x, U x → V x) → 0 < mass U → 0 < mass V
  measurable : (Ω → Prop) → Prop
  diff : ∀ E T : Ω → Prop, measurable E → measurable T → mass (fun x => E x ∧ ¬ T x) + mass (fun x => E x ∧ T x) = mass E
  cancel : ∀ a b : R, 0 < a → a + b ≠ b
  bound : ∀ h a b : R, a < h → h < b → a ≤ h ∧ ¬ (b ≤ h)

theorem support_gap {Ω R : Type} [LT R] [LE R] [Add R] [Zero R]
    (W : EventLaw Ω R) (q a b : Ω → R) (l u : R)
    (ma : W.measurable (fun x => a x ≤ q x)) (mb : W.measurable (fun x => b x ≤ q x))
    (trans : ∀ {a b c : R}, a < b → b < c → a < c)
    (pos : 0 < W.mass (fun x => l < q x ∧ q x < u ∧ a x < l ∧ u < b x)) :
    W.mass (fun x => a x ≤ q x ∧ b x ≤ q x) ≠ W.mass (fun x => a x ≤ q x) := by
  have h : 0 < W.mass (fun x => a x ≤ q x ∧ ¬ b x ≤ q x) := by
    refine W.positive_subset _ _ ?_ pos
    rintro x ⟨lq,qu,al,ub⟩
    exact W.bound _ _ _ (trans al lq) (trans qu ub)
  intro e
  apply W.cancel _ _ h
  exact (W.diff (fun x => a x ≤ q x) (fun x => b x ≤ q x) ma mb).trans e.symm

/-- The two rank assignments and support suffice. No permutation
    non-invariance or gap between chart cuts is postulated here. -/
theorem reference_recovery [DecidableEq U] [DecidableEq V] [DecidableEq D]
    (A : ProductChart (U × D) (V × D) F)
    (xs : List (Box U V D)) (cover : ∀ x, x ∈ xs)
    {Ω R : Type} [LT R] [LE R] [Add R] [Zero R]
    (W : EventLaw Ω R) (q a b : Ω → R) (l u : R)
    (ma : W.measurable (fun x => a x ≤ q x)) (mb : W.measurable (fun x => b x ≤ q x))
    (trans : ∀ {a b c : R}, a < b → b < c → a < c)
    (pos : 0 < W.mass (fun x => l < q x ∧ q x < u ∧ a x < l ∧ u < b x))
    (meetRank : F → F → R)
    (joint : meetRank A.flag (A.move flipDigit A.flag) =
      W.mass (fun x => a x ≤ q x ∧ b x ≤ q x))
    (single : meetRank A.flag A.flag = W.mass (fun x => a x ≤ q x))
    (x y : Box U V D) :
    x.1 = y.1 ↔ A.move (swap x y) A.flag = A.flag := by
  apply digit_recovery A xs cover meetRank _ x y
  rw [joint, single]
  exact support_gap W q a b l u ma mb trans pos


end Digits
end R2D.Addendum258

namespace R2D.Addendum258

/-! An independent finite realization of the action. This uses relations as flags,
    and demonstrates the consistency of the discrete hypotheses only. -/
abbrev Rel (X : Type) := X → X → Prop

def push {X : Type} (f : X → X) (r : Rel X) : Rel X :=
  fun x y => ∃ a b, f a = x ∧ f b = y ∧ r a b

def rows (I J : Type) : ProductChart I J (Rel (I × J)) where
  move := push
  unit := by
    intro r
    funext x y
    apply propext
    constructor
    · rintro ⟨a,b,e,d,k⟩
      exact (show a = x from e) ▸ (show b = y from d) ▸ k
    · exact fun h => ⟨x,y,rfl,rfl,h⟩
  mul := by
    intro f g _ _ r
    funext x y
    apply propext
    constructor
    · rintro ⟨a,b,e,d,k⟩
      exact ⟨g a,g b,e,d,a,b,rfl,rfl,k⟩
    · rintro ⟨_,_,e,d,a,b,rfl,rfl,k⟩
      exact ⟨a,b,e,d,k⟩
  flag := fun x y => x.1 = y.1
  congr := by
    intro p hp h
    obtain ⟨g,_,pg⟩ := hp
    funext x y
    apply propext
    constructor
    · rintro ⟨a,b,rfl,rfl,k⟩
      exact (h .upper a b).mp k
    · intro e
      refine ⟨g x,g y,pg x,pg y,(h .upper _ _).mpr ?_⟩
      change (p (g x)).1 = (p (g y)).1
      rwa [pg,pg]

theorem two_digit_change :
    (rows Bool Bool).move Prod.swap (rows Bool Bool).flag ≠ (rows Bool Bool).flag := by
  intro h
  have h₁ : (rows Bool Bool).move Prod.swap (rows Bool Bool).flag
      (false,false) (true,false) :=
    ⟨(false,false),(false,true),rfl,rfl,rfl⟩
  rw [h] at h₁
  exact Bool.false_ne_true h₁

theorem four_positions (x y : Bool × Bool) :
    x.1 = y.1 ↔ push (swap x y) (rows Bool Bool).flag = (rows Bool Bool).flag := by
  have hp : Perm (Prod.swap (α:=Bool) (β:=Bool)) := ⟨Prod.swap, fun _ => rfl, fun _ => rfl⟩
  apply recovery (rows Bool Bool) [(false,false),(false,true),(true,false),(true,true)]
    _ hp two_digit_change
  rintro ⟨a,b⟩; cases a <;> cases b <;> decide

end R2D.Addendum258
