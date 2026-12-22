import R2DProofs.Finish

/-!
# Elapsed count from enclosing compatibility

The relation describes admissible one-unit extensions. It may branch and
need not prescribe dynamics. A complete path is any admitted path from the
specified start to an accepted endpoint. An interval may have many paths.
Only prefixes belonging to some complete path enter the comparison.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Completions
open R2D.PartI.Carry
variable {X Y : Type} (R : X → X → Prop) (start : X) (done : X → Prop)

/-- The argument n counts edges of one realization. -/
inductive Walk : X → X → ℕ → Prop where
  | zero (x : X) : Walk x x 0
  | step {x y z : X} {k : ℕ} : R x y → Walk y z k → Walk x z (k+1)

variable {R start done}
theorem append {x y z : X} {i j : ℕ}
    (a : Walk R x y i) (b : Walk R y z j) : Walk R x z (i+j) := by
  induction a with
  | zero => simpa using b
  | step h _ ih => simpa [Nat.succ_add] using Walk.step h (ih b)

theorem cut {x z : X} {i j : ℕ} (p : Walk R x z (i+j)) :
    ∃ y, Walk R x y i ∧ Walk R y z j := by
  induction i generalizing x with
  | zero => exact ⟨x,.zero x,by simpa using p⟩
  | succ i ih =>
    rw [Nat.succ_add] at p
    cases p with
    | step a b =>
      obtain ⟨y,f,g⟩ := ih b
      exact ⟨y,.step a f,g⟩

variable (R start done)
def Remaining (x : X) (k : ℕ) := ∃ z, done z ∧ Walk R x z k

def Uniform (N : ℕ) := ∀ k, Remaining R done start k → k = N

/-- Receipt of an admitted prefix. Two paths may reach the same x. -/
def Prefix (x : X) (i : ℕ) := Walk R start x i ∧ ∃ k, Remaining R done x k

abbrev Position := {p : X × ℕ // Prefix R start done p.1 p.2}

def Exact (q : X → Y) :=
  Determines (fun p : Position R start done => q p.val.1) (fun p => p.val.2)

def Overlap (q : X → Y) :=
  ∀ x y i j, Prefix R start done x i → Prefix R start done y j → q x = q y →
    ∃ k, Remaining R done x k ∧ Remaining R done y k

variable {R start done} {N : ℕ} {q : X → Y}

theorem sum (u : Uniform R start done N) {x : X} {i k : ℕ}
    (a : Walk R start x i) (b : Remaining R done x k) : i+k = N := by
  obtain ⟨z,e,t⟩ := b
  exact u (i+k) ⟨z,e,append a t⟩

/-- Within an enclosing interval of fixed span, a single compatible suffix
length shared by equal readings suffices. No common source or path is needed. -/
theorem exact_iff (u : Uniform R start done N) :
    Exact R start done q ↔ Overlap R start done q := by
  rw [Exact,determines_iff]
  constructor
  · intro h x y i j a b e
    have eq : i = j := h ⟨(x,i),a⟩ ⟨(y,j),b⟩ e
    obtain ⟨k,hk⟩ := a.2
    obtain ⟨l,hl⟩ := b.2
    have f := sum u a.1 hk
    have g := sum u b.1 hl
    have kl : k = l := by omega
    exact ⟨k,hk,kl.symm ▸ hl⟩
  · rintro h ⟨⟨x,i⟩,a⟩ ⟨⟨y,j⟩,b⟩ e
    obtain ⟨k,hk,hl⟩ := h _ _ _ _ a b e
    exact Nat.add_right_cancel ((sum u a.1 hk).trans (sum u b.1 hl).symm)

/-- A fixed complete span alone forces the exact underlying position to
determine elapsed count. Future continuations of a position are part of R. -/
theorem position_exact (u : Uniform R start done N) : Exact R start done id := by
  apply (exact_iff u).mpr
  intro x y i j a _ e
  change x = y at e
  subst y
  obtain ⟨k,hk⟩ := a.2
  exact ⟨k,hk,hk⟩

/-- If all completed intervals carry one common end label, a uniform span
is also necessary for a count to be determined by that reading. -/
theorem uniform_of_end (e : Exact R start done q)
    (same : ∀ x y, done x → done y → q x = q y)
    (attained : Remaining R done start N) : Uniform R start done N := by
  rintro k ⟨x,hx,px⟩
  obtain ⟨y,hy,py⟩ := attained
  have a : Prefix R start done x k := ⟨px,0,x,hx,.zero x⟩
  have b : Prefix R start done y N := ⟨py,0,y,hy,.zero y⟩
  exact (determines_iff _ _).mp e ⟨(x,k),a⟩ ⟨(y,N),b⟩ (same _ _ hx hy)

/-- Equal labels agree on completion and on which immediate label can
come next. Concrete successors and the numbers of ways can differ. -/
structure Respects (R : X → X → Prop) (done : X → Prop) (q : X → Y) : Prop where
  endpoint : ∀ x y, q x = q y → done x → done y
  matchStep : ∀ x y z, q x = q y → R x z → ∃ w, R y w ∧ q z = q w

theorem preserve (h : Respects R done q) {x y : X} {k : ℕ} (e : q x = q y)
    (a : Remaining R done x k) : Remaining R done y k := by
  obtain ⟨z,d,p⟩ := a
  induction p generalizing y with
  | zero x => exact ⟨y,h.endpoint _ _ e d,.zero _⟩
  | step t _ ih =>
    obtain ⟨w,b,c⟩ := h.matchStep _ _ _ e t
    obtain ⟨v,hv,pv⟩ := ih c d
    exact ⟨v,hv,.step b pv⟩

theorem exact_of_respects (u : Uniform R start done N) (h : Respects R done q) :
    Exact R start done q := by
  apply (exact_iff u).mpr
  intro x y i j a _ e
  obtain ⟨k,hk⟩ := a.2
  exact ⟨k,hk,preserve h e hk⟩

theorem range_bound [Fintype Y] (e : Exact R start done q)
    (attained : Remaining R done start N) : N < Fintype.card Y := by
  obtain ⟨z,hz,p⟩ := attained
  have each (i : Fin (N+1)) : ∃ x, Prefix R start done x i.val := by
    have eq : N = i.val + (N-i.val) := by omega
    obtain ⟨x,a,b⟩ := cut (i := i.val) (j := N-i.val) (show Walk R start z (i.val+(N-i.val)) from
      eq ▸ p)
    exact ⟨x,a,N-i.val,z,hz,b⟩
  choose x hx using each
  let f : Fin (N+1) → Y := fun i => q (x i)
  have h : Function.Injective f := by
    intro i j a
    exact Fin.ext ((determines_iff _ _).mp e ⟨(x i,i.val),hx i⟩ ⟨(x j,j.val),hx j⟩ a)
  simpa using Fintype.card_le_of_injective f h

end R2D.Proofs.Completions
