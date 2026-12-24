import R2D201

/-! Regression examples for the tables and comparison records in Addendum 201. -/
namespace R2D201.Tests

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Dark marks in rows AC, AD, BD, BE, CE. -/
def dark : Fin 5 → Fin 5 → Bool :=
  ![![true,false,true,false,false],![true,false,false,true,false],
    ![false,true,false,true,false],![false,true,false,false,true],
    ![false,false,true,false,true]]

def disagreements (i j : Fin 5) : ℕ :=
  ([0,1,2,3,4].filter fun q => dark q i != dark q j).length

example : ∀ i j, disagreements i j =
    (![![0,4,2,2,4],![4,0,4,2,2],![2,4,0,4,2],![2,2,4,0,4],![4,2,2,4,0]] :
      Fin 5 → Fin 5 → ℕ) i j := by decide

def exceptionAt : Fin 5 → Fin 5 := ![3,1,4,2,0]

example : ∀ i q : Fin 5, dark q i = dark q (i+1) ↔ exceptionAt q = i := by decide
example : ∀ q, ([0,1,2,3,4].filter (dark q)).length = 2 := by decide

open R2D201.Transport
def fwd : List (Fin 5 × Bool) :=
  [(0,true),(1,true),(2,true),(3,true),(4,true)]
def back : List (Fin 5 × Bool) :=
  [(4,false),(3,false),(2,false),(1,false),(0,false)]
def loop2 : List (Fin 5 × Bool) := [(0,true),(0,false)]
def turn : Equiv.Perm (Fin 5) := Equiv.addRight 1

example : Trace turn 0 0 fwd := by
  unfold fwd
  repeat' apply Trace.forward
  exact Trace.stay _
example : Trace turn 0 0 back := by
  exact Trace.backward (s:=turn) (a:=4) (Trace.backward (s:=turn) (a:=3) (Trace.backward (s:=turn) (a:=2)
    (Trace.backward (s:=turn) (a:=1) (Trace.backward (s:=turn) (a:=0) (Trace.stay _)))))
example : ∀ i, current fwd i = 1 ∧ current back i = -1 := by decide
example : ∀ i, current loop2 i = 0 := by decide
example : ∀ i, current (fwd ++ fwd) i = 2 := by decide
example : ∀ i b, finalColor i fwd b = !b := by decide
example : ∀ i b, finalColor i (fwd ++ fwd) b = b := by decide
example : ∀ i, visits turn fwd i = 1 := by decide

/-- The first two positions merge when E is covered. -/
def cover : Contraction turn (Equiv.addRight (1 : Fin 4)) where
  point := ![0,0,1,2,3]
  cut := ![1,2,3,4]
  left := by decide
  right := by decide
  inside := by decide

example : cover.width 0 = 2 := by decide
example : cover.project fwd = [(0,true),(1,true),(2,true),(3,true)] := by decide
example : cover.inherited (visits turn fwd) 0 = 2 := by decide
example : visits (Equiv.addRight (1 : Fin 4)) (cover.project fwd) 0 = 1 := by decide
example : ∀ i, current (cover.project fwd) i = 1 := by decide

/-- The inverse in the four-mark example, after multiplication by eight. -/
def four : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5,-3,1,1; -3,5,-3,1; 1,-3,5,-3; 1,1,-3,5]
def inv8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3,2,0,-1; 2,4,2,0; 0,2,4,2; -1,0,2,3]
example : four * inv8 = 8 • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide
end R2D201.Tests
