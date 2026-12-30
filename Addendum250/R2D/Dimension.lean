import Std

/-!
# A dimension bound for independent exchanges

The argument works for a vector space over any field of characteristic other
than two. Only the displayed consequences of the vector space laws are used.
An upper bound d on dimension means that a list in which each vector is
outside the span of its successors has length at most d. No basis of common
eigenvectors is presumed.
-/
namespace R2D.Dimension

universe u v
variable {V : Type u} {K : Type v} {m n : Nat}

abbrev Bits (n : Nat) := Fin n → Bool

def put (a : Bool) (b : Bits n) : Bits (n+1) := Fin.cases a b

theorem put_inj {a : Bool} {b c : Bits n} (h : put a b = put a c) : b = c := by
  funext i
  simpa [put] using congrFun h i.succ

theorem put_diff (b c : Bits n) : put false b ≠ put true c := by
  intro h
  have e := congrFun h 0
  simp [put] at e

def profiles : (n : Nat) → List (Bits n)
  | 0 => [fun _ => false]
  | n+1 => (profiles n).map (put false) ++ (profiles n).map (put true)

theorem profiles_length (n : Nat) : (profiles n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [profiles,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem profiles_cover (x : Bits n) : x ∈ profiles n := by
  induction n with
  | zero =>
    have h : x = (fun _ => false) := by funext i; exact Fin.elim0 i
    exact h.symm ▸ List.mem_cons_self
  | succ n ih =>
    let tail : Bits n := fun i => x i.succ
    have eq : put (x 0) tail = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [put,tail]
    rw [profiles,List.mem_append]
    cases h : x 0
    · exact Or.inl (List.mem_map.mpr ⟨tail,ih tail,by rwa [h] at eq⟩)
    · exact Or.inr (List.mem_map.mpr ⟨tail,ih tail,by rwa [h] at eq⟩)

theorem profiles_nodup (n : Nat) : (profiles n).Nodup := by
  induction n with
  | zero => simp [profiles]
  | succ n ih =>
    rw [profiles, List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨ih.imp (fun ne eq => ne (put_inj eq)), ih.imp (fun ne eq => ne (put_inj eq)), ?_⟩
    intro x hx y hy
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    exact put_diff b c

theorem injection_bound {X : Type u} {Y : Type v} (xs : List X) (ys : List Y)
    (f : X → Y) (inj : ∀ a b, f a = f b → a = b)
    (uniq : xs.Nodup) (cover : ∀ a, a ∈ xs → f a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ne,un⟩ := List.nodup_cons.mp uniq
    have mem := cover a List.mem_cons_self
    have k := ih (ys.erase (f a)) un (by
      intro b hb
      have d : f b ≠ f a := fun e => ne ((inj b a e) ▸ hb)
      exact (List.mem_erase_of_ne d).mpr (cover b (List.mem_cons_of_mem _ hb)))
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at k
    simp only [List.length_cons]
    omega

theorem bits_bound (f : Bits m → Bits n) (inj : ∀ a b, f a = f b → a = b) : m ≤ n := by
  have h := injection_bound (profiles m) (profiles n) f inj (profiles_nodup m)
    (fun a _ => profiles_cover (f a))
  rw [profiles_length,profiles_length] at h
  apply Classical.byContradiction
  intro hi
  have k := Nat.pow_le_pow_right (n:=2) (by decide) (show n+1 ≤ m by omega)
  rw [Nat.pow_succ] at k
  have pos := Nat.pow_pos (n:=n) (show 0 < 2 by decide)
  omega

structure Space (V : Type u) (K : Type v) where
  z : V
  sub : V → V → V
  neg : V → V
  mul : K → V → V
  subzero : ∀ x y, sub x y = z ↔ x = y
  negneg : ∀ x, neg (neg x) = x
  negzero : neg z = z
  negfixed : ∀ x, x = neg x → x = z
  rev : ∀ x y, neg (sub x y) = sub y x
  negsub : ∀ x y, neg (sub x y) = sub (neg x) (neg y)
  middle : ∀ a b c d, sub (sub a b) (sub c d) = sub (sub a c) (sub b d)
  mulsub : ∀ k x y, mul k (sub x y) = sub (mul k x) (mul k y)
  mulneg : ∀ k x, mul k (neg x) = neg (mul k x)

variable (S : Space V K)

inductive Span (xs : List V) : V → Prop where
  | zero : Span xs S.z
  | ofMem {x} : x ∈ xs → Span xs x
  | diff {x y} : Span xs x → Span xs y → Span xs (S.sub x y)
  | neg {x} : Span xs x → Span xs (S.neg x)
  | mul (k : K) {x} : Span xs x → Span xs (S.mul k x)

def Independent : List V → Prop
  | [] => True
  | x :: xs => ¬ Span S xs x ∧ Independent xs

def DimensionAtMost (d : Nat) : Prop := ∀ xs, Independent S xs → xs.length ≤ d

structure Linear (f : V → V) : Prop where
  zero : f S.z = S.z
  diff : ∀ x y, f (S.sub x y) = S.sub (f x) (f y)
  neg : ∀ x, f (S.neg x) = S.neg (f x)
  mul : ∀ k x, f (S.mul k x) = S.mul k (f x)

variable {S}

theorem span_image {f : V → V} (lin : Linear S f) {xs ys : List V}
    (onXs : ∀ x, x ∈ xs → Span S ys (f x)) {x} (hx : Span S xs x) :
    Span S ys (f x) := by
  induction hx with
  | zero => rw [lin.zero]; exact .zero
  | ofMem h => exact onXs _ h
  | diff _ _ a b => rw [lin.diff]; exact .diff a b
  | neg _ a => rw [lin.neg]; exact .neg a
  | mul k _ a => rw [lin.mul]; exact .mul _ a

theorem linear_sub {f g : V → V} (h : Linear S f) (k : Linear S g) :
    Linear S (fun x => S.sub (f x) (g x)) where
  zero := (S.subzero _ _).mpr (h.zero.trans k.zero.symm)
  diff x y := by rw [h.diff,k.diff,S.middle]
  neg x := by rw [h.neg,k.neg,S.negsub]
  mul a x := by rw [h.mul,k.mul,S.mulsub]

def signed (S : Space V K) (b : Bool) (x : V) : V := if b then S.neg x else x

theorem linear_signed (S : Space V K) (b : Bool) : Linear S (signed S b) := by
  cases b
  · exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  · exact ⟨S.negzero,S.negsub,fun _ => rfl,fun a x => (S.mulneg a x).symm⟩

structure Flips (S : Space V K) (m : Nat) where
  op : Bits m → V → V
  lin : ∀ i, Linear S (op i)
  twice : ∀ i x, op i (op i x) = x
  comm : ∀ i j x, op i (op j x) = op j (op i x)
  faithful : ∀ i j, (∀ x, op i x = op j x) → i = j


namespace Flips
variable (T : Flips S m)

def Common (x : V) : Prop := x ≠ S.z ∧ ∀ i, T.op i x = x ∨ T.op i x = S.neg x

noncomputable def bit (x : V) (i : Bits m) : Bool := by
  classical
  exact if T.op i x = x then false else true

theorem bit_spec {x} (h : T.Common x) (i : Bits m) :
    T.op i x = signed S (T.bit x i) x := by
  classical
  unfold bit
  split
  · exact ‹T.op i x = x›
  · exact (h.2 i).resolve_left ‹_›

/-- Move a nonzero vector into a common eigenspace without losing a
    distinction already specified by a pair of opposite actions. -/
theorem separate (i j : Bits m) (hne : i ≠ j) :
    ∃ x, T.Common x ∧ T.bit x i ≠ T.bit x j := by
  have existsVec : ∃ x, T.op i x ≠ T.op j x := by
    apply Classical.byContradiction
    intro bad
    exact hne (T.faithful i j fun x => Classical.byContradiction
      fun ne => bad ⟨x,ne⟩)
  obtain ⟨u,hu⟩ := existsVec
  have get (l : List (Bits m)) :
      ∃ x, x ≠ S.z ∧ T.op i x = S.neg (T.op j x) ∧
        ∀ k ∈ l, T.op k x = x ∨ T.op k x = S.neg x := by
    induction l with
    | nil =>
      refine ⟨S.sub (T.op i u) (T.op j u), fun e => hu ((S.subzero _ _).mp e), ?_,
        by simp⟩
      rw [(T.lin i).diff, (T.lin j).diff, T.twice, T.twice,S.rev,T.comm i j]
    | cons a l ih =>
      obtain ⟨x,nx,opp,h⟩ := ih
      by_cases fix : T.op a x = x
      · refine ⟨x,nx,opp,?_⟩
        intro k mem
        rcases List.mem_cons.mp mem with rfl|k'
        · exact .inl fix
        · exact h k k'
      refine ⟨S.sub (T.op a x) x,fun e => fix ((S.subzero _ _).mp e),?_,?_⟩
      · rw [(T.lin i).diff,(T.lin j).diff,T.comm i a,T.comm j a,opp,
          (T.lin a).neg,S.negsub]
      intro k mem
      rw [(T.lin k).diff]
      rcases List.mem_cons.mp mem with rfl|k'
      · exact .inr (by rw [T.twice,S.rev])
      rw [T.comm k a]
      rcases h k k' with e|e
      · exact .inl (by rw [e])
      · exact .inr (by rw [e,(T.lin a).neg,S.negsub])
  obtain ⟨x,nx,opp,h⟩ := get (profiles m)
  have common : T.Common x := ⟨nx,fun k => h _ (profiles_cover k)⟩
  refine ⟨x,common,?_⟩
  intro eq
  have same : T.op i x = T.op j x := by
    rw [T.bit_spec common i, T.bit_spec common j,eq]
  have zero := S.negfixed _ (same.symm.trans opp)
  exact nx (by rw [← T.twice j x,zero,(T.lin j).zero])

/-- A filter kills one sign profile and preserves every different
    profile that has the opposite sign on the chosen test. -/
theorem outside {xs : List V} {x}
    (hx : T.Common x) (all : ∀ y ∈ xs, T.Common y)
    (diff : ∀ y ∈ xs, T.bit x ≠ T.bit y) : ¬ Span S xs x := by
  induction xs generalizing x with
  | nil =>
    intro h
    have hh {ys : List V} {z} (p : Span S ys z) (e : ys = []) : z = S.z := by
      induction p with
      | zero => rfl
      | ofMem h => simp [e] at h
      | diff _ _ a b => exact (S.subzero _ _).mpr (a.trans b.symm)
      | neg _ a => rw [a,S.negzero]
      | mul k _ a =>
        rw [a]
        have t := S.mulsub k S.z S.z
        rw [(S.subzero _ _).mpr rfl,(S.subzero _ _).mpr rfl] at t
        exact t
    exact hx.1 (hh h rfl)
  | cons y ys ih =>
    have hy := all y List.mem_cons_self
    have witness : ∃ i, T.bit x i ≠ T.bit y i := by
      apply Classical.byContradiction
      intro bad
      exact diff y List.mem_cons_self (funext fun i =>
        Classical.byContradiction fun ne => bad ⟨i,ne⟩)
    obtain ⟨i,hi⟩ := witness
    let f := fun v => S.sub (T.op i v) (signed S (T.bit y i) v)
    have lin : Linear S f := linear_sub (T.lin _) (linear_signed _ _)
    have nx : f x ≠ S.z := by
      intro e
      have z := (S.subzero _ _).mp e
      rw [T.bit_spec hx] at z
      cases ex : T.bit x i <;> cases ey : T.bit y i <;>
        simp [ex,ey,signed] at hi z
      · exact hx.1 (S.negfixed _ z)
      · exact hx.1 (S.negfixed _ z.symm)
    have follow (k) : T.op k (f x) = signed S (T.bit x k) (f x) := by
      have commute : T.op k (f x) = f (T.op k x) := by
        unfold f
        rw [(T.lin k).diff,T.comm k i]
        cases T.bit y i <;> simp [signed,(T.lin k).neg]
      rw [commute,T.bit_spec hx k]
      cases T.bit x k <;> simp [signed,lin.neg]
    have hfx : T.Common (f x) := by
      refine ⟨nx,fun k => ?_⟩
      rw [follow]
      cases T.bit x k <;> simp [signed]
    have feq : T.bit (f x) = T.bit x := by
      funext k
      have eq := (T.bit_spec hfx k).symm.trans (follow k)
      cases e : T.bit (f x) k <;> cases a : T.bit x k <;> try rfl
      · exact False.elim (nx (S.negfixed _ (by simpa [e,a,signed] using eq)))
      · exact False.elim (nx (S.negfixed _ (by simpa [e,a,signed] using eq.symm)))
    intro hxmem
    apply ih hfx (fun z hz => all z (List.mem_cons_of_mem _ hz))
      (fun z hz => feq ▸ diff z (List.mem_cons_of_mem _ hz))
    apply span_image lin _ hxmem
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have zero : f z = S.z := (S.subzero _ _).mpr (T.bit_spec hy i)
      rw [zero]
      exact .zero
    have h := all z (List.mem_cons_of_mem _ hz)
    unfold f
    rw [T.bit_spec h i]
    have inside (a : Bool) : Span S ys (signed S a z) := by
      cases a
      · exact .ofMem hz
      · exact .neg (.ofMem hz)
    exact .diff (inside _) (inside _)


/-- Distinct simultaneous sign patterns give linearly independent witnesses. -/
theorem independent_signs (xs : List V) (h : ∀ x ∈ xs, T.Common x)
    (d : (xs.map T.bit).Nodup) : Independent S xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp d
    have hk : ∀ y ∈ xs, T.Common y := fun y k => h y (List.mem_cons_of_mem _ k)
    exact ⟨T.outside (h _ List.mem_cons_self) hk
      (fun y k e => ne (List.mem_map.mpr ⟨_,k,e.symm⟩)),ih hk rest⟩

noncomputable def observed (xs : List V) (i : Bits m) : Bits xs.length :=
  fun j => T.bit (xs.get j) i

/-- With fewer than m test vectors we can adjoin a new common eigenvector
    whose profile differs from every previous one. -/
theorem more (xs : List V) (h : xs.length < m) :
    ∃ y, T.Common y ∧ T.bit y ∉ xs.map T.bit := by
  have collision : ∃ i j, T.observed xs i = T.observed xs j ∧ i ≠ j := by
    apply Classical.byContradiction
    intro bad
    exact (Nat.not_le.mpr h) (bits_bound (T.observed xs) fun i j eq =>
      Classical.byContradiction (fun ne => bad ⟨i,j,eq,ne⟩))
  obtain ⟨i,j,eq,ne⟩ := collision
  obtain ⟨y,hy,dist⟩ := T.separate i j ne
  refine ⟨y,hy,?_⟩
  intro mem
  obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
  exact dist (by rw [← e]; exact congrFun eq k)

theorem independent_witnesses (k : Nat) (le : k ≤ m) :
    ∃ xs : List V, xs.length = k ∧ (∀ x ∈ xs, T.Common x) ∧ (xs.map T.bit).Nodup := by
  induction k with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨xs,l,all,d⟩ := ih (by omega)
    obtain ⟨x,hx,nx⟩ := T.more xs (by omega)
    refine ⟨x::xs, by simp [l],?_,List.nodup_cons.mpr ⟨nx,d⟩⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact hx
    · exact all _ mem

/-- For m independently reversible pairs, a faithful linear representation
    must have dimension at least m. A group law beyond commutation and
    involutivity of the 2^m independent exchanges is unnecessary. -/
theorem dimension_lower_bound {d : Nat} (T : Flips S m) (dim : DimensionAtMost S d) :
    m ≤ d := by
  obtain ⟨xs,l,h,distinct⟩ := T.independent_witnesses m (Nat.le_refl _)
  have hh := dim xs (T.independent_signs xs h distinct)
  rwa [l] at hh

end Flips
end R2D.Dimension
