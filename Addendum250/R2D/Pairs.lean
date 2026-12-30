import Std

/-!
# R²D Addendum 250. Any family of opposite pairs

Use two labels per pair. The arbitrary orientation convention calls the first
label positive and the second negative. A bijection preserving the pairing
acts by a permutation of the pairs and a choice of orientation in each.
These data determine a faithful signed permutation matrix. For a finite
enumeration of the pairs its trace counts fixed labels minus fixed pairs.
-/

namespace R2D.Pairs
universe u
variable {I : Type u}

abbrev Label (I : Type u) := I × Bool

def Bijective {X : Type u} (f : X → X) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def Permitted (f : Label I → Label I) : Prop :=
  Bijective f ∧ ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1

structure Signed (I : Type u) where
  move : I → I
  flip : I → Bool
  perm : Bijective move

def act (g : Signed I) (x : Label I) : Label I := (g.move x.1, x.2 ^^ g.flip x.1)

def unit (I : Type u) : Signed I :=
  ⟨id, fun _ => false, fun _ _ h => h, fun y => ⟨y,rfl⟩⟩

def comp (g h : Signed I) : Signed I where
  move i := g.move (h.move i)
  flip i := h.flip i ^^ g.flip (h.move i)
  perm := by
    constructor
    · exact fun x y e => h.perm.1 x y (g.perm.1 _ _ e)
    · intro y
      obtain ⟨x,rfl⟩ := g.perm.2 y
      obtain ⟨w,rfl⟩ := h.perm.2 x
      exact ⟨w,rfl⟩

theorem act_unit (x : Label I) : act (unit I) x = x := by
  simp [act,unit]

theorem act_comp (g h : Signed I) (x : Label I) :
    act (comp g h) x = act g (act h x) := by
  simp [act,comp,Bool.xor_assoc]

theorem act_injective (g h : Signed I) (e : act g = act h) : g = h := by
  have eq (i : I) : (g.move i, g.flip i) = (h.move i, h.flip i) := by
    simpa [act] using congrFun e (i,false)
  have a : g.move = h.move := funext fun i => congrArg Prod.fst (eq i)
  have b : g.flip = h.flip := funext fun i => congrArg Prod.snd (eq i)
  cases g; cases h; congr

theorem comp_unit (g : Signed I) : comp (unit I) g = g ∧ comp g (unit I) = g := by
  constructor <;> apply act_injective <;> funext x <;> rw [act_comp,act_unit]

theorem comp_assoc (f g h : Signed I) : comp (comp f g) h = comp f (comp g h) := by
  apply act_injective
  funext x
  simp only [act_comp]

theorem inverse_exists (g : Signed I) :
    ∃ h : Signed I, comp g h = unit I ∧ comp h g = unit I := by
  let k : I → I := fun j => Classical.choose (g.perm.2 j)
  have r (j : I) : g.move (k j) = j := Classical.choose_spec (g.perm.2 j)
  have l (j : I) : k (g.move j) = j := g.perm.1 _ _ (r (g.move j))
  have kd : Bijective k := by
    constructor
    · exact fun a b e => (r a).symm.trans ((congrArg g.move e).trans (r b))
    · exact fun j => ⟨g.move j,l j⟩
  let h : Signed I := ⟨k,fun j => g.flip (k j),kd⟩
  refine ⟨h,?_,?_⟩ <;> apply act_injective <;> funext x <;>
    simp [act,comp,h,unit,r,l]

theorem act_permitted (g : Signed I) : Permitted (act g) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    have same : x = y := g.perm.1 x y (congrArg Prod.fst e)
    subst y
    have k : (a ^^ g.flip x) = (b ^^ g.flip x) := congrArg Prod.snd e
    have c : ∀ u v t : Bool, (u ^^ t) = (v ^^ t) → u = v := by decide
    rw [c _ _ _ k]
  · rintro ⟨y,b⟩
    obtain ⟨x,rfl⟩ := g.perm.2 y
    exact ⟨(x,b ^^ g.flip x),by simp [act,Bool.xor_assoc]⟩
  · exact fun x y => ⟨fun e => congrArg g.move e, g.perm.1 _ _⟩

/-- Once the image of the first endpoint is known, the second is forced. -/
theorem second_endpoint {f : Label I → Label I} (hf : Permitted f) (i : I) :
    f (i,true) = ((f (i,false)).1, !(f (i,false)).2) := by
  have a := (hf.2 (i,true) (i,false)).mp rfl
  refine Prod.ext a (Bool.eq_not_of_ne ?_)
  intro b
  have h := hf.1.1 _ _ (Prod.ext a b)
  exact Bool.noConfusion (congrArg Prod.snd h)

theorem permitted_iff (f : Label I → Label I) : Permitted f ↔ ∃ g : Signed I, f = act g := by
  constructor
  · intro hf
    let move := fun i => (f (i,false)).1
    have perm : Bijective move := by
      constructor
      · intro i j h
        exact (hf.2 (i,false) (j,false)).mpr h
      · intro j
        obtain ⟨⟨i,b⟩,e⟩ := hf.1.2 (j,false)
        have k := (hf.2 (i,false) (i,b)).mp rfl
        exact ⟨i,k.trans (congrArg Prod.fst e)⟩
    refine ⟨⟨move,fun i => (f (i,false)).2,perm⟩,?_⟩
    funext x
    rcases x with ⟨i,b⟩
    cases b
    · simp [act,move]
    · simp [act,move,second_endpoint hf]
  · rintro ⟨g,rfl⟩
    exact act_permitted g

/-! ## Signed basis and entries -/

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  revert a b; decide

theorem sign_distinguishes (a b : Bool) : sign a = sign b ↔ a = b := by
  revert a b; decide

def basis (g : Signed I) (i : I) : I × Int := (g.move i,sign (g.flip i))

theorem basis_comp (g h : Signed I) (j : I) :
    basis (comp g h) j =
      ((basis g (basis h j).1).1,(basis g (basis h j).1).2 * (basis h j).2) := by
  simp [basis,comp,sign_xor,Int.mul_comm]

theorem basis_injective (g h : Signed I) (e : ∀ i, basis g i = basis h i) : g = h := by
  apply act_injective
  funext x
  have a : g.move x.1 = h.move x.1 := congrArg Prod.fst (e x.1)
  have b : g.flip x.1 = h.flip x.1 :=
    (sign_distinguishes _ _).mp (congrArg Prod.snd (e x.1))
  simp [act,a,b]

variable [DecidableEq I]

/-- Column j has a single nonzero entry, in row g.move j. -/
def entry (g : Signed I) (i j : I) : Int :=
  if g.move j = i then sign (g.flip j) else 0

theorem entry_unit (i j : I) : entry (unit I) i j = if i = j then 1 else 0 := by
  simp [entry,unit,sign,eq_comm]

theorem entry_comp (g h : Signed I) (i j : I) :
    entry (comp g h) i j = entry g i (h.move j) * sign (h.flip j) := by
  unfold entry
  change (if g.move (h.move j) = i then sign (h.flip j ^^ g.flip (h.move j)) else 0) = _
  split <;> simp [sign_xor,Int.mul_comm]

theorem matrix_injective (g h : Signed I) (e : ∀ i j, entry g i j = entry h i j) : g = h := by
  apply basis_injective
  intro j
  have eq := e (g.move j) j
  by_cases a : h.move j = g.move j
  · simp [entry,a] at eq
    simp [basis,a,eq]
  · simp [entry,a] at eq
    have ne : ∀ b : Bool, sign b ≠ 0 := by decide
    exact False.elim (ne _ eq)


/-- A sum with exactly one possible contributing index. -/
theorem single_term (xs : List I) (distinct : xs.Nodup) (k : I)
    (f : I → Int) (zero : ∀ i, k ≠ i → f i = 0) :
    (xs.map f).sum = if k ∈ xs then f k else 0 := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,List.sum_cons,ih nd]
    by_cases e : k = a
    · subst a; simp [absent]
    · simp [zero a e,List.mem_cons,e]

/-- Ordinary matrix multiplication on any complete duplicate-free list of indices. -/
theorem matrix_comp (g h : Signed I) (xs : List I)
    (distinct : xs.Nodup) (complete : ∀ k, k ∈ xs) (i j : I) :
    entry (comp g h) i j = (xs.map (fun k => entry g i k * entry h k j)).sum := by
  have z : ∀ k, h.move j ≠ k → entry g i k * entry h k j = 0 := by
    intro k e
    simp [entry,e]
  rw [entry_comp,single_term xs distinct (h.move j) _ z,if_pos (complete _)]
  simp [entry]

/-! ## Counting fixed labels and pairs -/

def labels (xs : List I) : List (Label I) :=
  xs.flatMap (fun i => [(i,false),(i,true)])

def fixedLabels (g : Signed I) (xs : List I) : Nat :=
  (labels xs).countP (fun x => decide (act g x = x))

def fixedPairs (g : Signed I) (xs : List I) : Nat :=
  xs.countP (fun i => decide (g.move i = i))

def trace (g : Signed I) (xs : List I) : Int :=
  (xs.map (fun i => entry g i i)).sum

omit [DecidableEq I] in
theorem labels_length (xs : List I) : (labels xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    change ((i,false) :: (i,true) :: labels l).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih,Nat.mul_succ]

omit [DecidableEq I] in
theorem mem_labels (x : Label I) (xs : List I) : x ∈ labels xs ↔ x.1 ∈ xs := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [labels,List.mem_flatMap]

omit [DecidableEq I] in
theorem labels_nodup (xs : List I) (nd : xs.Nodup) : (labels xs).Nodup := by
  induction xs with
  | nil => simp [labels]
  | cons i l ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    change ((i,false) :: (i,true) :: labels l).Nodup
    simp [List.nodup_cons,mem_labels,absent,ih rest]

theorem trace_one_pair (g : Signed I) (i : I) :
    entry g i i = (fixedLabels g [i] : Int) - (fixedPairs g [i] : Int) := by
  by_cases e : g.move i = i <;> cases h : g.flip i <;>
    simp [entry,sign,fixedLabels,fixedPairs,labels,List.countP_cons,act,e,h]

/-- A moving pair contributes zero. A fixed pair contributes +1 if both
    endpoints are fixed and −1 if they are exchanged. The formula holds
    even for a partial list, interpreted as a partial diagonal sum. -/
theorem trace_difference (g : Signed I) (xs : List I) :
    trace g xs = (fixedLabels g xs : Int) - (fixedPairs g xs : Int) := by
  induction xs with
  | nil => simp [trace,fixedLabels,fixedPairs,labels]
  | cons i l ih =>
    have a : fixedLabels g (i::l) = fixedLabels g [i] + fixedLabels g l := by
      simp only [fixedLabels,labels,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.countP_append]
    have b : fixedPairs g (i::l) = fixedPairs g [i] + fixedPairs g l := by
      simp [fixedPairs,List.countP_cons,Nat.add_comm]
    change entry g i i + trace g l = _
    rw [a,b,ih,trace_one_pair]
    omega

end R2D.Pairs

