/-
R²D • Local equality of replacement counts and the simultaneous limit
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std
namespace R2D.Balance
variable {X I J : Type} [DecidableEq I] [DecidableEq J]

def cell (P : X → I) (xs : List X) (x : X) :=
  xs.filter fun y => decide (P y = P x)

def size (P : X → I) (xs : List X) (x : X) :=
  (cell P xs x).length

def LocalBalance (P : X → I) (Q : X → J) (xs : List X) :=
  ∀ x ∈ xs, size P xs x = size Q xs x

def Joint (P : X → I) (Q : X → J) (xs : List X) :=
  ∀ x ∈ xs, ∀ y ∈ xs, P x = P y → Q x = Q y → x = y

theorem size_cons (P : X → I) (xs : List X) (x y : X) :
    size P (x::xs) y = size P xs y + (if P x = P y then 1 else 0) := by
  unfold size cell
  by_cases h : P x = P y <;> simp [List.filter_cons,h]

/-- A list of distinct second answers can gain at most one member in total
when one entry is added to the catalogue. -/
theorem sum_step (Q : X → J) (xs ys : List X) (x : X)
    (hd : ys.Pairwise (fun a b => Q a ≠ Q b)) :
    (ys.map (size Q (x::xs))).sum ≤ (ys.map (size Q xs)).sum + 1 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.pairwise_cons.mp hd
    simp only [List.map_cons, List.sum_cons, size_cons]
    by_cases h : Q x = Q y
    · have he : ys.map (size Q (x::xs)) = ys.map (size Q xs) := by
        apply List.map_congr_left
        intro z hz
        rw [size_cons,if_neg (show Q x ≠ Q z by rw [h]; exact hn _ hz),Nat.add_zero]
      rw [he,if_pos h]
      omega
    · rw [if_neg h]
      have hh := ih ht
      omega

theorem disjoint_size (Q : X → J) (xs ys : List X)
    (hd : ys.Pairwise (fun a b => Q a ≠ Q b)) :
    (ys.map (size Q xs)).sum ≤ xs.length := by
  induction xs with
  | nil =>
    have empty : ∀ y ∈ ys, size Q [] y = 0 := fun _ _ => rfl
    rw [List.map_eq_replicate_iff.mpr empty,List.sum_replicate_nat]
    simp
  | cons x xs ih =>
    have hh := sum_step Q xs ys x hd
    rw [List.length_cons]
    omega

/-- The t entries sharing the first answer have t different second
answers, each occurring t times, even when other class sizes differ. -/
theorem square_bound (P : X → I) (Q : X → J) (xs : List X)
    (nd : xs.Nodup) (hj : Joint P Q xs) (hb : LocalBalance P Q xs) (x : X) :
    size P xs x * size P xs x ≤ xs.length := by
  let ys := cell P xs x
  have mem : ∀ y ∈ ys, y ∈ xs ∧ P y = P x := by
    intro y hy
    simpa [ys,cell] using hy
  have nd' : ys.Nodup := nd.sublist List.filter_sublist
  have hd : ys.Pairwise (fun a b => Q a ≠ Q b) := by
    have aux : ∀ zs : List X, zs.Nodup → (∀ y ∈ zs, y ∈ ys) →
        zs.Pairwise (fun a b => Q a ≠ Q b) := by
      intro zs hz hsub
      induction zs with
      | nil => exact List.Pairwise.nil
      | cons y zs ih =>
        obtain ⟨hn,ht⟩ := List.nodup_cons.mp hz
        refine List.pairwise_cons.mpr ⟨?_,ih ht (fun z h => hsub z (List.mem_cons_of_mem _ h))⟩
        intro z h e
        obtain ⟨hy,py⟩ := mem y (hsub y (by simp))
        obtain ⟨hz',pz⟩ := mem z (hsub z (List.mem_cons_of_mem _ h))
        have eq := hj y hy z hz' (py.trans pz.symm) e
        exact hn (eq.symm ▸ h)
    exact aux ys nd' (fun _ h => h)
  have he : ∀ y ∈ ys, size Q xs y = size P xs x := by
    intro y hy
    obtain ⟨h,py⟩ := mem y hy
    rw [← hb y h]
    simp [size,cell,py]
  have bound := disjoint_size Q xs ys hd
  rw [List.map_eq_replicate_iff.mpr he,List.sum_replicate_nat] at bound
  exact bound

theorem size_pos (P : X → I) (xs : List X) (x : X) (hx : x ∈ xs) :
    0 < size P xs x := by
  apply List.length_pos_of_mem (a:=x)
  simp [cell,hx]

/-- A point has t−1 alternatives retaining the first answer and t−1
retaining the second. The rest have neither. Equality has only one
nontrivial case. -/
theorem local_gap (n t : Nat) (hn : 1 < n) (ht : 0 < t) (hs : t*t ≤ n) :
    t - 1 ≤ n + 1 - 2*t ∧
    (t - 1 = n + 1 - 2*t ↔ n = 4 ∧ t = 2) := by
  by_cases h : t ≤ 2
  · have one : t = 1 ∨ t = 2 := by omega
    rcases one with e|e <;> subst t <;> omega
  · have p := Nat.mul_le_mul_right t (show 3 ≤ t by omega)
    omega

def first (P : X → I) (xs : List X) (x : X) := size P xs x - 1
def neither (P : X → I) (xs : List X) (x : X) := xs.length + 1 - 2 * size P xs x

/-- Summing the pointwise gap gives a strict obstruction to equal
agreement counts outside the four-alternative comparison. -/
theorem aggregate_iff (P : X → I) (Q : X → J) (xs : List X) (hn : 1 < xs.length)
    (nd : xs.Nodup) (hj : Joint P Q xs) (hb : LocalBalance P Q xs) :
    (xs.map (first P xs)).sum = (xs.map (neither P xs)).sum ↔
      xs.length = 4 ∧ ∀ x ∈ xs, size P xs x = 2 := by
  have aux : ∀ ys : List X, (∀ y ∈ ys, y ∈ xs) →
      (ys.map (first P xs)).sum ≤ (ys.map (neither P xs)).sum ∧
      ((ys.map (first P xs)).sum = (ys.map (neither P xs)).sum ↔
       ∀ y ∈ ys, xs.length = 4 ∧ size P xs y = 2) := by
    intro ys sub
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h : first P xs y ≤ neither P xs y ∧
          (first P xs y = neither P xs y ↔ xs.length = 4 ∧ size P xs y = 2) :=
        local_gap _ _ hn (size_pos P xs y (sub _ (by simp))) (square_bound P Q xs nd hj hb y)
      obtain ⟨hle,he⟩ := ih (fun z hz => sub z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
      rw [← h.2, ← he]
      omega
  rw [(aux xs (fun _ h => h)).2]
  constructor
  · intro hall
    have hm : ∃ x, x ∈ xs := by cases xs with
      | nil => simp at hn
      | cons a as => exact ⟨a,by simp⟩
    obtain ⟨x,hx⟩ := hm
    exact ⟨(hall x hx).1,fun y hy => (hall y hy).2⟩
  · exact fun h y hy => ⟨h.1,h.2 y hy⟩

end R2D.Balance
