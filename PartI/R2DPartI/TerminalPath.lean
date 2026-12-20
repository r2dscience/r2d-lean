import R2DPartI.Hierarchy

/-!
# Terminal limits, integer backgrounds, and the reading of a return

A shared background count at successive comparisons is an extra
identification. The first part tests it on positions of one macrostate
record. The second part tests exact repeated ratios on integer counts.
The final level theorem requires the same comparison to apply **between
levels**. It is not an inference from the number of steps in one record.
No numerical value is assigned to terminal asymmetry.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.TerminalPath
open Returns TerminalOrientation Realization

/-- P3 and P5 on an oriented asymmetric comparison of a subordinate
closure, read at two consecutive positions of the enclosing record. -/
def Loss (u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ (i k : ℕ) (η : ℝ), 0 < i ∧ 0 < k ∧ FiniteEfficiency η i k ∧
    SecondLaw (Real.log ((v : ℝ) / u)) η

theorem grows {u v : ℕ} (h : Loss u v) : u < v := by
  obtain ⟨hu,hv,i,k,η,hi,hk,three,five⟩ := h
  have a : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have b : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have e := (Real.log_pos_iff (div_pos b a).le).mp (finite_background hi hk three five).1
  exact_mod_cast (one_lt_div a).mp e

variable {M : Type} (p : Path M) (b : Fin (p.length+1) → ℕ)

theorem increasing (h : ∀ j : Fin p.length, Loss (b j.castSucc) (b j.succ)) :
    StrictMono b :=
  Fin.strictMono_iff_lt_succ.mpr fun j => grows (h j)

/-- Under strict oriented losses, a background that can be read from
a macrostate alone is possible exactly when no macrostate repeats. -/
theorem state_iff (h : ∀ j : Fin p.length, Loss (b j.castSucc) (b j.succ)) :
    Carry.Determines p.state b ↔ Function.Injective p.state := by
  rw [Carry.determines_iff]
  exact ⟨fun d _ _ e => (increasing p b h).injective (d _ _ e),
    fun inj _ _ e => congrArg b (inj e)⟩

/-- Only endpoint agreement of the reading is needed for openness. -/
theorem open_iff (ne : 0 < p.length)
    (h : ∀ j : Fin p.length, Loss (b j.castSucc) (b j.succ)) :
    IsOpen p ↔ (finish p = start p → b (Fin.last p.length) = b 0) := by
  constructor
  · exact fun u e => (u e).elim
  · intro d e
    have a := (increasing p b h).injective (d e)
    have := congrArg Fin.val a
    simp at this
    omega

/-- Applying a state-only reading and strict losses to every level
indiscriminately would forbid nonempty *local* returns too. -/
theorem return_obstruction (r : Return M) (ne : 0 < r.val.length)
    (u : Fin (r.val.length+1) → ℕ)
    (h : ∀ j : Fin r.val.length, Loss (u j.castSucc) (u j.succ)) :
    ¬ Carry.Determines r.val.state u := by
  intro d
  exact ((open_iff r.val u ne h).mpr (fun e =>
    (Carry.determines_iff r.val.state u).mp d _ _ e)) r.property

variable {s r n : ℕ}

/-- The exact integer equation at efficiency s/r. -/
theorem step_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (hr : 0 < r) :
    SecondLaw (Real.log ((v : ℝ) / u)) ((s : ℝ) / r) ↔ v*s = r*u := by
  rw [background_cross_product (by positivity) (by positivity)
    (by positivity) (by positivity)]
  norm_cast

/-- The same sequence of counts can occur over a closed two-step
macrostate record. The two readings of the repeated label differ. -/
theorem hidden_return :
    ∃ (q : Return Bool) (u : Fin (q.val.length+1) → ℕ), 0 < q.val.length ∧
      (∀ j : Fin q.val.length, Loss (u j.castSucc) (u j.succ)) ∧
      ¬ Carry.Determines q.val.state u := by
  let q := roundTrip false
  let u : Fin (q.val.length+1) → ℕ := fun j => 4 ^ j.val
  have ne : 0 < q.val.length := by decide
  have h (j : Fin q.val.length) : Loss (u j.castSucc) (u j.succ) := by
    have pos (a : Fin (q.val.length+1)) : 0 < u a := by unfold u; positivity
    refine ⟨pos _,pos _,1,1,((1 : ℕ) : ℝ)/((4 : ℕ) : ℝ),by decide,by decide,
      by norm_num [FiniteEfficiency, factor],
      (step_iff (s := 1) (r := 4) (pos _) (pos _) (by decide) (by decide)).mpr ?_⟩
    simp [u, pow_succ, mul_comm]
  exact ⟨q,u,ne,h,return_obstruction q ne u h⟩

/-- An exact chain of n steps uses the same positive integer on the
two sides of each join. Other entries of the function are ignored. -/
def Chain (s r n : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ j ≤ n, 0 < u j) ∧ ∀ j < n, u (j+1) * s = r * u j

theorem chain_iff (u : ℕ → ℕ) (pos : ∀ j ≤ n, 0 < u j) (hs : 0 < s) (hr : 0 < r) :
    Chain s r n u ↔ ∀ j < n,
      SecondLaw (Real.log ((u (j+1) : ℝ) / u j)) ((s : ℝ) / r) := by
  have e (j : ℕ) (hj : j < n) :=
    step_iff (pos j hj.le) (pos (j+1) hj) hs hr
  exact ⟨fun h j hj => (e j hj).mpr (h.2 j hj), fun h =>
    ⟨pos, fun j hj => (e j hj).mp (h j hj)⟩⟩

theorem accumulate {u : ℕ → ℕ} (h : Chain s r n u) :
    u n * s ^ n = r ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : Chain s r n u := ⟨fun j hj => h.1 j (Nat.le_succ_of_le hj),
      fun j hj => h.2 j (Nat.lt_succ_of_lt hj)⟩
    calc
      u (n+1) * s ^ (n+1) = u (n+1) * s * s ^ n := by rw [pow_succ]; ring
      _ = r * (u n * s ^ n) := by rw [h.2 n (by omega), mul_assoc]
      _ = r ^ (n+1) * u 0 := by rw [ih a, pow_succ]; ring

theorem endpoints_dvd {u : ℕ → ℕ} (h : Chain s r n u) (cop : Nat.Coprime s r) :
    s ^ n ∣ u 0 ∧ r ^ n ∣ u n := by
  have c := cop.pow n n
  constructor
  · exact c.dvd_of_dvd_mul_left (by rw [← accumulate h]; exact dvd_mul_left _ _)
  · exact c.symm.dvd_of_dvd_mul_right (by rw [accumulate h]; exact dvd_mul_right _ _)

/-- Sharp endpoint test. At a fixed reduced efficiency, the initial and
final counts must carry *the same* positive multiplier. Conversely that
multiplier constructs the entire chain with integer intermediate counts. -/
theorem exact_span (a z : ℕ) (hs : 0 < s) (hr : 0 < r) (cop : Nat.Coprime s r) :
    (∃ u, Chain s r n u ∧ u 0 = a ∧ u n = z) ↔
      ∃ t : ℕ, 0 < t ∧ a = s ^ n * t ∧ z = r ^ n * t := by
  constructor
  · rintro ⟨u,h,rfl,rfl⟩
    obtain ⟨t,ht⟩ := (endpoints_dvd h cop).1
    refine ⟨t, (Nat.pos_of_mul_pos_left (ht ▸ h.1 0 (by omega) : 0 < s ^ n * t)),ht,?_⟩
    apply mul_right_cancel₀ (show s ^ n ≠ 0 by positivity)
    rw [accumulate h, ht]
    ring
  · rintro ⟨t,ht,rfl,rfl⟩
    let u := fun j : ℕ => r ^ j * s ^ (n-j) * t
    refine ⟨u,⟨fun j _ => by unfold u; positivity,?_⟩,by simp [u],by simp [u]⟩
    intro j hj
    have e : s ^ (n-j) = s ^ (n-(j+1)) * s := by
      conv => lhs; rw [show n-j = n-(j+1)+1 by omega, pow_succ]
    unfold u
    rw [pow_succ, e]
    ring

/-- The smallest two consecutive realizations at i = k = 5. -/
theorem two_steps :
    FiniteEfficiency (25/36) 5 5 ∧
    (∀ a z, (∃ u, Chain 25 36 2 u ∧ u 0 = a ∧ u 2 = z) ↔
      ∃ t : ℕ, 0 < t ∧ a = 625*t ∧ z = 1296*t) ∧
    Chain 25 36 2 (fun j => if j = 0 then 625 else if j = 1 then 900 else 1296) := by
  refine ⟨by norm_num [FiniteEfficiency,factor], fun a z =>
    exact_span (s := 25) (r := 36) (n := 2) a z (by decide) (by decide) (by decide), ?_⟩
  constructor
  · intro j _
    dsimp
    split <;> first | decide | split <;> decide
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

/-- Fixed reduced efficiency. There is an infinite forward continuation
with positive integer counts precisely when s = 1. -/
theorem unbounded_iff (hs : 0 < s) (hr : 0 < r) (cop : Nat.Coprime s r) :
    (∃ u : ℕ → ℕ, ∀ n, Chain s r n u) ↔ s = 1 := by
  constructor
  · rintro ⟨u,h⟩
    by_contra ne
    have bound := Nat.le_of_dvd ((h (u 0)).1 0 (by omega)) (endpoints_dvd (h (u 0)) cop).1
    exact not_le_of_gt (Nat.lt_pow_self (show 1 < s by omega)) bound
  · rintro rfl
    exact ⟨fun j => r^j, fun n => ⟨fun _ _ => by positivity,
      fun _ _ => by simp [pow_succ, mul_comm]⟩⟩

/-- A changing efficiency can remove the divisibility obstruction.
The pair 4·4^m, 9·4^m is followed by 16·4^m. Each step shares its
endpoint with the next one. Both reduced numerators exceed one. -/
theorem alternating :
    FiniteEfficiency (4/9) 2 2 ∧ FiniteEfficiency (9/16) 3 3 ∧
    ∃ a z : ℕ → ℕ, ∀ m,
      0 < a m ∧ 0 < z m ∧
      SecondLaw (Real.log ((z m : ℝ) / a m)) (4/9) ∧
      SecondLaw (Real.log ((a (m+1) : ℝ) / z m)) (9/16) := by
  refine ⟨by norm_num [FiniteEfficiency,factor],by norm_num [FiniteEfficiency,factor],
    fun m => 4 * 4^m, fun m => 9 * 4^m, ?_⟩
  intro m
  dsimp
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [background_cross_product (by positivity) (by positivity)
      (by norm_num) (by norm_num)]
    push_cast
    ring
  · rw [background_cross_product (by positivity) (by positivity)
      (by norm_num) (by norm_num)]
    push_cast
    rw [pow_succ]
    ring

/-! ## A conditional cross-level reading

A connected interval of realized integer indices carries *one* positive
integer at each level. Reusing the end of one comparison as the start
of the next is an extra hypothesis when comparisons belong to different
levels. The result makes no assumption of an external finite capacity.
-/

structure Stitched (live : ℤ → Prop) (counts : ℤ → ℕ) (s r : ℕ) : Prop where
  convex : ∀ x y z, live x → live z → x ≤ y → y ≤ z → live y
  positive : ∀ x, live x → 0 < counts x
  law : ∀ x, live x → live (x+1) →
    SecondLaw (Real.log ((counts (x+1) : ℝ) / counts x)) ((s : ℝ) / r)

variable {live : ℤ → Prop} {counts : ℤ → ℕ}

theorem segment (h : Stitched live counts s r) (hs : 0 < s) (hr : 0 < r)
    (x : ℤ) (t : ℕ) (hx : live x) (hz : live (x+t)) :
    Chain s r t (fun j => counts (x+j)) := by
  have ok (j : ℕ) (hj : j ≤ t) : live (x+j) := h.convex x _ (x+t) hx hz (by omega) (by omega)
  apply (chain_iff _ (fun j hj => h.positive _ (ok j hj)) hs hr).mpr
  intro j hj
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
    h.law (x+j) (ok j hj.le) (by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc]
      using (ok (j+1) hj))

theorem gap (h : Stitched live counts s r) (hs : 1 < s) (hr : 1 < r)
    (cop : Nat.Coprime s r) {x z : ℤ} (hx : live x) (hz : live z) (order : x ≤ z) :
    z - x < counts x ∧ z - x < counts z := by
  let t := (z-x).toNat
  have eq : x + (t : ℤ) = z := by unfold t; omega
  have hd := endpoints_dvd (segment h (by omega) (by omega) x t hx (by rwa [eq])) cop
  rw [eq, Nat.cast_zero, add_zero] at hd
  have a := lt_of_lt_of_le (Nat.lt_pow_self hs) (Nat.le_of_dvd (h.positive x hx) hd.1)
  have b' := lt_of_lt_of_le (Nat.lt_pow_self hr) (Nat.le_of_dvd (h.positive z hz) hd.2)
  omega

/-- A single anchor bounds the extent in either direction, so both
realized endpoints are attained. No fixed finite index set is assumed. -/
theorem levels (h : Stitched live counts s r) (hs : 1 < s) (hr : s < r)
    (cop : Nat.Coprime s r) {x : ℤ} (hx : live x) :
    ∃ lo hi, live lo ∧ live hi ∧ ∀ j, live j → lo ≤ j ∧ j ≤ hi := by
  let c := counts x
  let indices := ((Finset.range (2*c+1)).image (fun j : ℕ => x - (c : ℤ) + j)).filter live
  have spec (j : ℤ) : j ∈ indices ↔ live j := by
    unfold indices
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hj => ⟨?_,hj⟩⟩
    have upper : j-x < c := by
      rcases le_total x j with h'|h'
      · exact (gap h hs (by omega) cop hx hj h').1
      · have hp : 0 < c := h.positive x hx
        omega
    have lower : x-j < c := by
      rcases le_total j x with h'|h'
      · exact (gap h hs (by omega) cop hj hx h').2
      · have hp : 0 < c := h.positive x hx
        omega
    exact Finset.mem_image.mpr ⟨(j-x+c).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  obtain ⟨lo,hlo,hi,hhi,ext⟩ := extrema indices ⟨x,(spec x).mpr hx⟩
  exact ⟨lo,hi,(spec lo).mp hlo,(spec hi).mp hhi,fun j hj => ext j ((spec j).mpr hj)⟩

/-- Joint sufficient conditions for the order-theoretic endpoints and
openness of the upper macrostate path. No inference of causal priority
from the direction of an already ordered comparison is made here. -/
theorem terminal (h : Stitched live counts s r) (hs : 1 < s) (hr : s < r)
    (cop : Nat.Coprime s r) {x : ℤ} (hx : live x) (paths : ℤ → Path M)
    (top : ∀ j, live j → (∀ i, live i → i ≤ j) →
      0 < (paths j).length ∧ ∃ u : Fin ((paths j).length+1) → ℕ,
        (∀ a : Fin (paths j).length, Loss (u a.castSucc) (u a.succ)) ∧
        (finish (paths j) = start (paths j) → u (Fin.last (paths j).length) = u 0)) :
    ∃ lo hi, live lo ∧ live hi ∧ (∀ j, live j → lo ≤ j ∧ j ≤ hi) ∧ IsOpen (paths hi) := by
  obtain ⟨lo,hi,l,u,bounds⟩ := levels h hs hr cop hx
  obtain ⟨ne,v,losses,read⟩ := top hi u (fun i hi' => (bounds i hi').2)
  exact ⟨lo,hi,l,u,bounds,(open_iff _ v ne losses).mpr read⟩

end R2D.PartI.TerminalPath
