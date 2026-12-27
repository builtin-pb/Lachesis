import Kernels.AllReduce.CountControl

/-! # The positions of accesses to control words

The first vector has four words, then only the push reads the two due lengths. Only the captain of the norm can reach the final spin, fence and three stores. -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C)

/-- An asynchronous increment from lane zero of block b. -/
def Added (r j b : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, ∃ y v, t.1.val = norm j r ∧ t.2.1.val = b ∧ t.2.2.val = 0 ∧
    H.X.ev y = .own t (t,entry t.1.val+52) 0 (.issue .elem) ∧
    H.X.ev x = .unit y ⟨heapBytes t.1.val 8 32 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩

namespace Control
variable {H : History S C} (A : H.Control) (t : S.Thread)

def reader (i : Nat) : VectorRead := if i < 4 then A.first t else A.lengths t

def atRead (C : Calls) (t : S.Thread) (i : Nat) : Nat :=
  if t.1.val % 16 < 8 then
    if i < 4 then pushRead (S := S) C t else pushRead (S := S) C t + 1
  else entry t.1.val + 20

def Read (r j i : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, (t.1.val = AllReduce.push j r ∧ i < 6 ∨ t.1.val = AllReduce.norm j r ∧ i < 4) ∧
    H.X.ev x = .own t (t,atRead (S := S) C t i) 0 (.acc ⟨heapBytes t.1.val 8 (4*i) 4,
      .read .weak .ret ((A.reader t i).told.own (i%4))⟩)

def Spin (r j : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, ∃ k u v, t.1.val = AllReduce.norm j r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧
    H.X.ev x = .own t (t,A.grid t+29) k (.acc ⟨heapBytes t.1.val 8 32 4,.read (.strong .relaxed .sys) u v⟩)

def Poll (r j : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = AllReduce.norm j r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧
    H.X.ev x = .own t (t,A.grid t+29) 1 (.acc ⟨heapBytes t.1.val 8 32 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .lt 32 false (C.rows.getD j 0) true)) ((A.reply t).own 1)⟩)

def revised : List Nat := Norm.low ((A.first t).get 0) ((A.first t).get 1)
  ((A.first t).get 2) ((A.first t).get 3) ++ Norm.high (C.rows.getD (t.1.val/16) 0)

def atStore (i : Nat) : Nat := A.grid t + (if i < 4 then 42 else 47)

def Store (r j i : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = AllReduce.norm j r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧ i < 8 ∧
    H.X.ev x = .own t (t,A.atStore t i) 0 (.acc ⟨heapBytes t.1.val 8 (4*i) 4,
      .write .weak ((A.revised t).getD i 0 % 2^32)⟩)

def Reset (r j : Nat) (x : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = AllReduce.norm j r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧
    H.X.ev x = .own t (t,A.grid t+48) 0 (.acc ⟨heapBytes t.1.val 8 32 4,.write .weak 0⟩)

def AccessAt (r i : Nat) (x : H.E) : Prop :=
  ∃ j, A.Read r j i x ∨ A.Store r j i x ∨
    (i = 8 ∧ ((∃ b, H.Added r j b x) ∨ A.Spin r j x ∨ A.Reset r j x))

end Control
end Lachesis.AllReduce.History
