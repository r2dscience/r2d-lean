import R2D.Basic

/-! Two binary classifications with singleton intersections determine the
addresses. Fixing the first reading and moving every state forces the update. -/
namespace R2D.Addendum259.Enclosure

structure Readings (X : Type) where
  first : X → Bool
  second : X → Bool
  joint : ∀ i j, ∃ x, first x = i ∧ second x = j
  separate : ∀ x y, first x = first y → second x = second y → x = y

variable {X : Type} (p : Readings X)

def address (x : X) : State := (p.first x, p.second x)

theorem one_per_cell (i j : Bool) :
    ∃ x, address p x = (i,j) ∧ ∀ y, address p y = (i,j) → y = x := by
  obtain ⟨x,hx,hy⟩ := p.joint i j
  refine ⟨x,Prod.ext hx hy,?_⟩
  intro y e
  exact p.separate y x ((congrArg Prod.fst e).trans hx.symm)
    ((congrArg Prod.snd e).trans hy.symm)

theorem addr_injective (x y : X) (e : address p x = address p y) : x = y :=
  p.separate x y (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem opposite (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem forced (g : X → X) :
    ((∀ x, p.first (g x) = p.first x) ∧ (∀ x, g x ≠ x)) ↔
    ∀ x, address p (g x) = step (address p x) := by
  constructor
  · rintro ⟨same, moves⟩ x
    exact Prod.ext (same x) (opposite _ _ fun e => moves x (p.separate _ _ (same x) e))
  · intro h
    refine ⟨fun x => congrArg Prod.fst (h x), ?_⟩
    intro x e
    have b := congrArg Prod.snd (h x)
    rw [e] at b
    change p.second x = !(p.second x) at b
    cases v : p.second x <;> simp [v] at b

theorem exists_unique_update :
    ∃ g : X → X, ((∀ x, p.first (g x) = p.first x) ∧ (∀ x, g x ≠ x)) ∧
      ∀ h : X → X, (∀ x, p.first (h x) = p.first x) → (∀ x, h x ≠ x) → h = g := by
  have k (x : X) := one_per_cell p (p.first x) (!p.second x)
  let g := fun x => Classical.choose (k x)
  have hg (x : X) : address p (g x) = step (address p x) := (Classical.choose_spec (k x)).1
  refine ⟨g, (forced p g).mpr hg, ?_⟩
  intro h fixed moves
  funext x
  exact addr_injective p _ _ (((forced p h).mp ⟨fixed,moves⟩ x).trans (hg x).symm)

theorem transport {Y : Type} (f : X → X) (k : Y → Y) (e : X → Y)
    (h : ∀ x, e (f x) = k (e x)) (n : Nat) (x : X) :
    e (iter f n x) = iter k n (e x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, h, ih, iter]

theorem all_depths (g : X → X) (fixed : ∀ x, p.first (g x) = p.first x)
    (moves : ∀ x, g x ≠ x) (n : Nat) (x : X) :
    address p (iter g n x) = iter step n (address p x) :=
  transport g step _ ((forced p g).mp ⟨fixed,moves⟩) n x

def model : Readings State where
  first := row
  second := col
  joint i j := ⟨(i,j),rfl,rfl⟩
  separate _ _ a b := Prod.ext a b

theorem table : step A = B ∧ step B = A ∧ step C = D ∧ step D = C := by decide

theorem no_fixed (x : State) : step x ≠ x := by
  obtain ⟨u,v⟩ := x
  cases v <;> simp [step]

theorem twice (x : State) : step (step x) = x := by simp [step]

theorem iter_two (n : Nat) (x : State) : iter step (n+2) x = iter step n x :=
  twice _

/-- An induced computation exists precisely when the equivalence relation is
preserved. A section supplies an input representative for each class. -/
theorem computation_iff {Y : Type} (q : X → Y) (s : Y → X) (hs : ∀ y, q (s y) = y)
    (g : X → X) :
    (∃ f : Y → Y, ∀ x, q (g x) = f (q x)) ↔
      ∀ x y, q x = q y → q (g x) = q (g y) := by
  constructor
  · rintro ⟨f,h⟩ x y hxy
    rw [h,h,hxy]
  · intro h
    exact ⟨fun y => q (g (s y)),fun x => h x (s (q x)) (hs _).symm⟩

theorem class_map_unique {Y : Type} (q : X → Y) (s : Y → X) (hs : ∀ y, q (s y) = y)
    {f k : Y → Y} (h : ∀ x, f (q x) = k (q x)) : f = k := by
  funext y
  simpa only [hs] using h (s y)

/-- A detector reporting only whether the state is A loses predictive
closure.  B and C give the same answer, but their successors disagree. -/
def atA (x : State) := x == A

theorem no_singleton_rule :
    ¬ ∃ f : Bool → Bool, ∀ x, atA (step x) = f (atA x) := by
  rintro ⟨f,h⟩
  have b : true = f false := h B
  have c : false = f false := h C
  exact Bool.false_ne_true (c.trans b.symm)

def switches (x : State) : Int × Int := (sign (row x), sign (col x))
def flip (u : Int × Int) : Int × Int := (u.1, -u.2)

theorem sign_injective (a b : Bool) : sign a = sign b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem switch_injective (s t : State) (h : switches s = switches t) : s = t :=
  Prod.ext ((sign_injective _ _).mp (congrArg Prod.fst h))
           ((sign_injective _ _).mp (congrArg Prod.snd h))

theorem switch_range (u v : Int) :
    (∃ s, switches s = (u,v)) ↔ (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    cases x <;> cases y <;> simp [switches,sign,row,col] at h <;> omega
  · rintro ⟨rfl|rfl,rfl|rfl⟩
    · exact ⟨A,rfl⟩
    · exact ⟨B,rfl⟩
    · exact ⟨C,rfl⟩
    · exact ⟨D,rfl⟩

theorem flip_step (x : State) : switches (step x) = flip (switches x) := by
  obtain ⟨_,v⟩ := x
  cases v <;> rfl

theorem physical_trace (n : Nat) (s : State) :
    switches (iter step n s) = iter flip n (switches s) :=
  transport step flip switches flip_step n s

end R2D.Addendum259.Enclosure
