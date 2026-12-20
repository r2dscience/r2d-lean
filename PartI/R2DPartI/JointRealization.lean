import R2DPartI.OpposedExchange
import R2DPartI.TerminalPath
import R2DPartI.LegConsistency

/-!
# A two-level realization for every positive binary split

The ordered top occurrence supplies a family of permitted subordinate
returns. The state comparison uses a common positive copy count n on
both legs. Complete leg counts use the directed marked comparison in
OpposedExchange. These are separate count domains as in Part I §3.6.5.

Each extension has a column and a place in that column. The two contexts
have independent column counts. The productive condition admits the
first k places per column. The sign of the interval reverses on return.
One unit at each level and equal recurrence counts are model choices.
The terminal order and its action on the subordinate paths are supplied
by the enclosure. The construction proves consistency, not uniqueness.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.JointRealization
open Realization OpposedExchange LegConsistency Returns TerminalOrientation

/-- Directed difference of log counts, source then target. -/
def diff (s t : ℕ) := Real.log (t : ℝ) - Real.log (s : ℝ)

theorem ratio {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    diff s t = Real.log ((t : ℝ)/s) :=
  (Real.log_div (Nat.cast_pos.mpr ht).ne' (Nat.cast_pos.mpr hs).ne').symm

theorem product {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    diff (a*b) (c*d) = diff a c + diff b d := by
  simp only [diff,Nat.cast_mul,Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne',
    Real.log_mul (Nat.cast_pos.mpr hc).ne' (Nat.cast_pos.mpr hd).ne']
  ring

theorem axis {t : ℕ} (p : 0 < t) : diff t (t+1) = increment t := by
  rw [ratio p (Nat.succ_pos _),increment,Nat.cast_succ]

/-- A native choice, a copy, a column, and one admitted place. -/
abbrev Slots (w n a c : ℕ) := ((Fin w × Fin n) × Fin a) × Fin c

theorem size (w n a c : ℕ) : Fintype.card (Slots w n a c) = w*n*a*c := by
  simp [Slots]

/-- x,y are native sizes. The available extensions per native choice
are a*p and b*q. A common cutoff c selects places inside each column.
R is obtained from the change in column heights. -/
def Leg (x y n a b p q c : ℕ) (R A : ℝ) : Prop :=
  c ≤ p ∧ c ≤ q ∧
  Proportional (diff (x*n) (y*n)) (diff x y) 0 ∧
  diff p q = R ∧ asymmetry (diff (a*p) (b*q)) R = A ∧
  BiasedOccupancy (diff (Fintype.card (Slots x n a c)) (Fintype.card (Slots y n b c)))
    (diff (x*n) (y*n)) (asymmetry (diff (a*p) (b*q)) R)

theorem leg {x y n a b p q c : ℕ} {R A : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (cp : c ≤ p) (cq : c ≤ q)
    (r : diff p q = R) (z : diff a b = A) :
    Leg x y n a b p q c R A := by
  have e : diff (x*n) (y*n) = diff x y := by
    rw [product hx hn hy hn]; simp [diff]
  have asym : asymmetry (diff (a*p) (b*q)) R = A := by
    rw [product ha (hc.trans_le cp) hb (hc.trans_le cq),r,z,asymmetry,add_sub_cancel_right]
  refine ⟨cp,cq,by simp [Proportional,e],r,asym,?_⟩
  rw [BiasedOccupancy,asym,size,size,
    product (by positivity) hc (by positivity) hc,product (Nat.mul_pos hx hn) ha
      (Nat.mul_pos hy hn) hb,z]
  simp [diff]

def Local (i k d n : ℕ) : Prop :=
  Leg k i n k (k+1) k (k+1) k (increment k * 1) (increment k) ∧
  Leg i k n d (d+1) (k+1) k k (increment k * (-1)) (increment d) ∧
  diff (k*n) (i*n) + diff (i*n) (k*n) = 0

theorem contexts {i k d n : ℕ} (hi : 0 < i) (hk : 0 < k) (hd : 0 < d) (hn : 0 < n) :
    Local i k d n := by
  refine ⟨leg hk hi hn hk (Nat.succ_pos _) hk le_rfl (Nat.le_succ _) ?_ (axis hk),
    leg hi hk hn hd (Nat.succ_pos _) hk (Nat.le_succ _) le_rfl ?_ (axis hd),?_⟩
  · rw [axis hk,mul_one]
  · rw [mul_neg_one,← axis hk]; unfold diff; ring
  · unfold diff; ring

/-- P4 applied to the net possibility less retention in the two contexts.
The productive and background readings are the separate log expansions
of the k and d axes. The common recurrence count can be any positive r. -/
def net (k d : ℕ) :=
  asymmetry (diff (k*k) ((k+1)*(k+1))) (increment k * 1) +
  asymmetry (diff (d*(k+1)) ((d+1)*k)) (increment k * (-1))

theorem recurrence {k d r : ℕ} (hk : 0 < k) (hd : 0 < d) (hr : 0 < r) :
    net k d = increment k + increment d ∧
    0 < net k d ∧ RecurrenceLaw (net k d) (increment k) (increment d) 1 r r := by
  obtain ⟨a,b,_⟩ := contexts one_pos hk hd one_pos
  have eq : net k d = increment k + increment d := congrArg₂ (· + ·)
    a.2.2.2.2.1 b.2.2.2.2.1
  rw [eq,RecurrenceLaw,div_self (Nat.cast_pos.mpr hr).ne',mul_one,mul_one]
  exact ⟨rfl,add_pos (increment_bounds hk).1 (increment_bounds hd).1,rfl⟩

/-- The top comparison acts on the two subordinate peers. Its reversed
order permits the opposite starting class. This is a stipulated action. -/
def allowed : Carry.Family (ℕ × ℕ) Bool (fun _ => Return Bool) :=
  fun e w => ∀ a, (w a).val.state 0 = decide (e.2 < e.1)

def TwoLevels (u v : ℕ) : Prop :=
  (∀ j : Fin 2, 0 ≤ j ∧ j ≤ 1) ∧
  (¬ ∃ j : Fin 2, 1 < j) ∧
  (∃ p : Path ℕ, start p = u ∧ finish p = v ∧ IsOpen p) ∧
  (∀ a, Carry.Permits allowed (u,v) ⟨a,roundTrip false⟩) ∧
  (∀ a, ¬ Carry.Permits allowed (v,u) ⟨a,roundTrip false⟩) ∧
  (∀ a, Carry.Permits allowed (v,u) ⟨a,roundTrip true⟩)

theorem endpoints {u v : ℕ} (h : TerminalPath.Loss u v) : TwoLevels u v := by
  have lt := TerminalPath.grows h
  let p : Path ℕ := ⟨1, fun j => if j.val = 0 then u else v, by
    intro j
    have eq : j = 0 := Subsingleton.elim _ _
    subst j
    exact lt.ne⟩
  refine ⟨by decide, by decide,⟨p,rfl,rfl,lt.ne'⟩,?_,?_,?_⟩
  · intro a
    exact ⟨fun _ => roundTrip false, fun _ => (decide_eq_false (not_lt.mpr lt.le)).symm,rfl⟩
  · rintro a ⟨w,hw,e⟩
    have c := hw a
    have z : (w a).val.state 0 = false := congrArg (fun t : Return Bool => t.val.state 0) e
    exact Bool.false_ne_true (z.symm.trans (c.trans (decide_eq_true lt)))
  · intro a
    exact ⟨fun _ => roundTrip true, fun _ => (decide_eq_true lt).symm,rfl⟩

/-- Joint consistency for arbitrary positive i,k,d,n,r. P1 and P2 use
state slots in their given configurations. P3 counts complete opposed
legs. P4 and P5 use the same upper occurrence with separate readings.
P6 here means the stated two-level endpoint and compatibility properties. -/
theorem simultaneous (U : Type) [Fintype U] [Nonempty U] {i k d n r : ℕ}
    (hi : 0 < i) (hk : 0 < k) (hd : 0 < d) (hn : 0 < n) (hr : 0 < r) :
    let H := centralAll U i k
    let L := opposedAll U i k
    let η := efficiency H L
    let u := i*k
    let v := (i+1)*(k+1)
    Local i k d n ∧ FiniteEfficiency η i k ∧
    RecurrenceLaw (net k d) (increment k) (increment d) 1 r r ∧
    SecondLaw (diff u v) η ∧ TwoLevels u v ∧
    (∃ f : Forward H L, BackgroundChoice.Minimum (high (P := H)) u ∧
      BackgroundChoice.Minimum (low f) v) := by
  obtain ⟨f,lo,up,p3,p5,_⟩ := unrestricted U hi hk
  have pu := Nat.mul_pos hi hk
  have pv := Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos k)
  have h : SecondLaw (Real.log ((((i+1)*(k+1) : ℕ) : ℝ) / (↑(i*k : ℕ) : ℝ)))
      (efficiency (centralAll U i k) (opposedAll U i k)) := by
    push_cast
    exact p5
  exact ⟨contexts hi hk hd hn,p3,(recurrence hk hd hr).2.2,
    (ratio pu pv).symm ▸ h,endpoints ⟨pu,pv,i,k,_,hi,hk,p3,h⟩,⟨f,lo,up⟩⟩

/-- Each native alternative has a*p possible extensions. -/
theorem mean_count {w a p : ℕ} (hw : 0 < w) :
    Readings.K w (↑(w*(a*p) : ℕ) : ℝ) = (a : ℝ) * p := by
  unfold Readings.K
  push_cast
  have h : (w : ℝ) ≠ 0 := (Nat.cast_pos.mpr hw).ne'
  field_simp

theorem increment_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : increment a = increment b) : a = b := by
  have x : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have y : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  unfold increment at h
  have eq := Real.log_injOn_pos (div_pos (by positivity) x) (div_pos (by positivity) y) h
  have c := (div_eq_div_iff x.ne' y.ne').mp eq
  exact_mod_cast (show (a : ℝ) = b by linarith)

/-- The upper recurrence reading and the increment of background agree
only on the diagonal d=i of this family. P3 and P5 leave d free. -/
theorem same_increment_iff {i k d : ℕ} (hi : 0 < i) (hk : 0 < k) (hd : 0 < d) :
    net k d = diff (i*k) ((i+1)*(k+1)) ↔ d = i := by
  rw [(recurrence hk hd one_pos).1,
    product hi hk (Nat.succ_pos _) (Nat.succ_pos _),axis hi,axis hk,
    add_comm (increment i),add_right_inj]
  exact ⟨increment_injective hd hi,congrArg increment⟩

theorem example_counts :
    Fintype.card (Slots 3 1 3 3) = 27 ∧ Fintype.card (Slots 2 1 4 3) = 24 ∧
    Fintype.card (Slots 3 1 5 3) = 45 ∧
    efficiency (centralAll Unit 2 3) (opposedAll Unit 2 3) = 1/2 ∧
    net 3 4 ≠ diff 6 12 := by
  obtain ⟨_,_,_,p3,_⟩ := unrestricted Unit (show 0 < 2 by decide) (show 0 < 3 by decide)
  refine ⟨by norm_num [size],by norm_num [size],by norm_num [size],?_,?_⟩
  · rw [show efficiency _ _ = _ from p3]
    norm_num [factor]
  · exact mt (same_increment_iff (i:=2) (k:=3) (d:=4) (by decide) (by decide)
      (by decide)).mp (by decide)

end R2D.PartI.JointRealization
