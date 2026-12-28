import Kernels.FA4Backward.Main.Alloc
import Kernels.FA4Backward.Main.Counted

/-! # What the handle proof needs of each thread's records

Only a writer has to be identified at the handle and hand-over byte.
For barrier five we use its visits in program order. A sync may be
followed by another visit, an arrive may not. The last visit need
not have returned, or even have all its stages present.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Exec Script

variable {S : Launches}

def Grant (H : History S) (t : S.Thread) (i : Nat) : Prop :=
  ∃ m r, (H.runs t)[i]? = some r ∧ shape t (.alloc t) m r ∧ r.fails = false

def Visit (H : History S) (t : S.Thread) (i : Nat) (wait : Bool) : Prop :=
  ∃ pc m r, (H.runs t)[i]? = some r ∧ shape t (.barrier t pc 5 416 wait) m r ∧ r.fails = false

def gate (c : Nat) : Place := (some 1,.bar c 5)

structure Census (H : History S) : Prop where
  writes : ∀ c l e, (l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c) →
    H.X.In e l → ¬H.X.IsInit e → H.X.Writes e →
      ∃ t : S.Thread, ∃ i k y, H.X.ev e = .own t (t,i) k y ∧ Grant H t i
  gates : ∀ c e, H.X.In e (gate c) → ¬H.X.IsInit e →
    ∃ t : S.Thread, ∃ i k y w, H.X.ev e = .own t (t,i) k y ∧
      tid t < 416 ∧ Visit H t i w
  last : ∀ t : S.Thread, t.1.val = 1 → ∀ i j w, i < j →
    Visit H t i false → Visit H t j w → H.Present t j → False
  grant : ∀ t : S.Thread, t.1.val = 1 → tid t = 384 → ∀ i w,
    Visit H t i w → H.Present t i → ∃ j < i, Grant H t j
  load : ∀ t : S.Thread, t.1.val = 1 → ∀ i v,
    (H.runs t)[i]? = some (handleRead t v) → H.Covered t i → ∃ j < i, Visit H t j true

end Lachesis.Backward.Main.Handle
