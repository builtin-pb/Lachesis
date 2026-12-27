import Kernels.MoeDispatch.Combine.Bounds
import Kernels.MoeDispatch.Combine.Shared
import Kernels.MoeDispatch.Combine.Read
import Kernels.MoeDispatch.Combine.Theory

/-! # The records of one loop iteration

Both branches process four 32-bit words of one output row. Each
present source contributes one vector. For an absent source the
registers contain two positive BF16 zeros in each word. -/

namespace Lachesis.Dispatch.Combine
open Front
open AllReduce (sharedBytes readVec writeVec Track Record Location reply)

structure Fetch where
  told : Told
  pick : Pick

def Fetch.zero : Fetch := ⟨.all,.all⟩

def matrix (n : Nat) (u : Nat → Fetch) (k w : Nat) : Nat :=
  if k < n then reply (u k).told (u k).pick w else 0

theorem zero_pad (n : Nat) (u : Nat → Fetch) : padded n (matrix n u) := by
  intro k hk w _
  exact ite_eq_right (Nat.not_lt_of_le hk)

structure Vector where
  input : Nat → Fetch
  out : Nat → Nat

def Vector.correct (n : Nat) (v : Vector) : Prop := Packed n (matrix n v.input) v.out

def Short.delay (n : Nat) := if n = 0 then 10 else if n = 1 then 16 else 19

def Long.delay (n : Nat) := 91+3*n

def readAt (n k i : Nat) : Nat :=
  if n ≤ 2 then if k = 0 then i+11 else i+16
  else if k < 6 then i+9+15*k else i+84+14*(k-5)

def gap (n k : Nat) := if n ≤ 2 ∧ k = 0 then 3 else 2

def saveAt (n i : Nat) :=
  if n ≤ 2 then i + Short.delay n + 39 else i + Long.delay n + 138

def cost (n : Nat) := if n ≤ 2 then Short.delay n + 43 else Long.delay n + 143

def pull (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows) (a i k : Nat) (f : Fetch) :
    List (Nat × Record) :=
  let p := readAt d.count k i
  [(p,oneRead (sharedBytes κ x sourcesName (8*k) 8) (.num (pointer C j r d k))),
   (p+gap d.count k, readVec (heapVec κ (d.peer k) (row C j r d k + 16*a) 4 4) .weak f.told)]

def pulls (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows) (a i : Nat) (f : Nat → Fetch) :
    List (Nat × Record) :=
  (List.range d.count).flatMap fun k => pull κ x C j r d a i k (f k)

def store (κ x a : Nat) (v : Nat → Nat) : Record :=
  writeVec (heapVec κ 8 (x*rowBytes + 16*a) 4 4) .weak 4 [v 0,v 1,v 2,v 3]

def body (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows) (a i : Nat) (v : Vector) :
    List (Nat × Record) :=
  pulls κ x C j r d a i v.input ++ [(saveAt d.count i,store κ x a v.out)]

def trips (u : Nat) := (895-u)/256+1

def vectors (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows)
    (u i z : Nat) (v : Nat → Vector) : List (Nat × Record) :=
  (List.range z).flatMap fun t => body κ x C j r d (u+256*t) (i+cost d.count*t) (v t)

def Sources (good : Record → Prop) (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows) : Prop :=
  ∀ k < d.count, Known good (sharedBytes κ x sourcesName (8*k) 8) (pointer C j r d k)

theorem cover (u : Nat) (hu : u < 256) (k : Nat) :
    k < trips u ↔ u+256*k < 896 := by unfold trips; omega

end Lachesis.Dispatch.Combine
