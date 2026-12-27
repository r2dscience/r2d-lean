/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 217. How many paired readings identify a correspondence?
-/
import R2D.Components217
import R2D.Readings217

namespace R2D.Addendum217.Calibration

/-- Permutations of the first n labels, extended by identity outside the test.
The extension makes even a request outside the range harmless. -/
structure Dictionary (n : Nat) where
  read : Nat → Nat
  maps : ∀ x, x < n → read x < n
  inj : ∀ x y, read x = read y → x = y
  onto : ∀ y, ∃ x, read x = y
  outside : ∀ x, n ≤ x → read x = x

variable {n : Nat}

/-- Restriction to exactly the n labels used in the article. -/
def inside (p : Dictionary n) (x : Fin n) : Fin n := ⟨p.read x.val,p.maps _ x.isLt⟩

theorem all_labels_reached (p : Dictionary n) (y : Fin n) :
    ∃ x, inside p x = y := by
  obtain ⟨x,hx⟩ := p.onto y.val
  have small : x < n := by
    by_cases h : n ≤ x
    · have ho := p.outside x h
      omega
    · omega
  exact ⟨⟨x,small⟩,Fin.ext hx⟩

theorem finite_same_classes {T : Type} (p : Dictionary n) (f : Fin n → T) :
    Reads (common id (inside p)) f ∧ Reads (joint id (inside p)) f := by
  have h : Reads id f := fun _ _ e => congrArg f e
  have h' : Reads (inside p) f := by
    intro x y e
    exact congrArg f (Fin.ext (p.inj _ _ (congrArg Fin.val e)))
  exact ⟨(common_iff _ _ _).mpr ⟨h,h'⟩,joint_can_only_gain _ _ _ h⟩

/-- The last untested position must receive the only unused answer. -/
theorem all_but_one (p q : Dictionary n) (last : Nat)
    (seen : ∀ x, x < n → x ≠ last → p.read x = q.read x) : p.read = q.read := by
  have rest : ∀ x, x ≠ last → p.read x = q.read x := by
    intro x ne
    by_cases inside : x < n
    · exact seen x inside ne
    · exact (p.outside x (by omega)).trans (q.outside x (by omega)).symm
  funext x
  by_cases ne : x ≠ last
  · exact rest x ne
  obtain ⟨y,hy⟩ := q.onto (p.read x)
  have e : y = x := by
    by_cases same : y = last
    · omega
    · exact p.inj _ _ ((rest y same).trans hy)
  exact hy.symm.trans (congrArg q.read e)

theorem enough_tests (p q : Dictionary n)
    (seen : ∀ x ∈ List.range (n-1), p.read x = q.read x) : p.read = q.read := by
  exact all_but_one p q (n-1) (fun x hx hne => seen x (List.mem_range.mpr (by omega)))

private def swap (u v x : Nat) : Nat := if x = u then v else if x = v then u else x

private theorem undo_swap (u v x : Nat) : swap u v (swap u v x) = x := by
  unfold swap
  (repeat' split) <;> omega

private def switch (p : Dictionary n) {u v : Nat} (hu : u < n) (hv : v < n) :
    Dictionary n where
  read x := p.read (swap u v x)
  maps x hx := p.maps _ (by unfold swap; (repeat' split) <;> omega)
  inj x y h := by
    have t := congrArg (swap u v) (p.inj _ _ h)
    simpa only [undo_swap] using t
  onto y := by
    obtain ⟨x,hx⟩ := p.onto y
    exact ⟨swap u v x, by simp only [undo_swap,hx]⟩
  outside x hx := by
    have e : swap u v x = x := by unfold swap; (repeat' split) <;> omega
    exact (congrArg p.read e).trans (p.outside _ hx)

private theorem missing (xs : List Nat) (count : xs.length < n) :
    ∃ x, x < n ∧ x ∉ xs := by
  apply Classical.byContradiction
  intro no
  have sub : List.range n ⊆ xs := by
    intro x hx
    exact Classical.byContradiction (fun h => no ⟨x,List.mem_range.mp hx,h⟩)
  have t := count_subset217 List.nodup_range sub
  rw [List.length_range] at t
  omega

theorem two_unseen (p : Dictionary n) (xs : List Nat) (few : xs.length < n-1) :
    ∃ q : Dictionary n, p.read ≠ q.read ∧ ∀ x ∈ xs, p.read x = q.read x := by
  obtain ⟨u,hu,mu⟩ := missing (n := n) xs (by omega)
  obtain ⟨v,hv,mv⟩ := missing (n := n) (u::xs) (by simp; omega)
  obtain ⟨ne,mv⟩ := (not_or.mp (mt List.mem_cons.mpr mv))
  refine ⟨switch p hu hv,?_,?_⟩
  · intro same
    have e := p.inj _ _ (congrFun same u)
    change u = swap u v u at e
    exact ne (by simpa [swap] using e.symm)
  · intro x hx
    have nu : x ≠ u := fun h => mu (h ▸ hx)
    have nv : x ≠ v := fun h => mv (h ▸ hx)
    simp [switch,swap,nu,nv]

abbrev Policy := List (Nat × Nat) → Nat

/-- The next request may depend on the entire transcript, newest first. -/
def run (p : Dictionary n) (ask : Policy) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 =>
    let prev := run p ask k
    (ask prev,p.read (ask prev)) :: prev

private theorem length_run (p : Dictionary n) (ask : Policy) (k : Nat) :
    (run p ask k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run,ih]

private theorem replay (p q : Dictionary n) (ask : Policy) (k : Nat)
    (same : ∀ x ∈ (run p ask k).map Prod.fst, p.read x = q.read x) :
    run p ask k = run q ask k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun x hx => same x (by simp only [run,List.map_cons]; exact List.mem_cons_of_mem _ hx))
    have now := same (ask (run p ask k)) (by simp [run])
    simp only [run,← prev,now]

theorem adaptive_lower_bound (p : Dictionary n) (ask : Policy) (k : Nat) (few : k < n-1) :
    ∃ q : Dictionary n, p.read ≠ q.read ∧ run p ask k = run q ask k := by
  obtain ⟨q,ne,hs⟩ := two_unseen p ((run p ask k).map Prod.fst) (by simpa [length_run])
  exact ⟨q,ne,replay p q ask k hs⟩

/-- A cyclic offset is a much smaller family of dictionaries. -/
def offset (d : Nat) (hd : d < n) : Dictionary n where
  read x := if x < n then (if x+d < n then x+d else x+d-n) else x
  maps x hx := by (repeat' split) <;> omega
  inj x y h := by (repeat' split at h) <;> omega
  onto y := by
    by_cases hy : y < n
    · by_cases h : d ≤ y
      · exact ⟨y-d, by (repeat' split) <;> omega⟩
      · exact ⟨n+y-d, by (repeat' split) <;> omega⟩
    · exact ⟨y, by simp [hy]⟩
  outside x hx := by (repeat' split) <;> omega

theorem one_offset_test (d : Nat) (hd : d < n) : (offset d hd).read 0 = d := by
  simp [offset,hd,show 0 < n by omega]

theorem two_offsets (hn : 2 ≤ n) :
    (offset 0 (show 0 < n by omega)).read ≠ (offset 1 (show 1 < n by omega)).read := by
  intro eq
  have bad := congrFun eq 0
  simp only [one_offset_test] at bad
  contradiction

end R2D.Addendum217.Calibration
