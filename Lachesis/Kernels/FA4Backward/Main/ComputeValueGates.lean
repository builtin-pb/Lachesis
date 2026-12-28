import Kernels.FA4Backward.Main.ForwardIndex

/-! # The two tensor-memory endpoints at their script positions -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script

variable {S : Launches}

def GrantCells (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c : Nat) (g : H.E) : Prop :=
  ∃ t : S.Thread, Active D t ∧ warp t = 12 ∧ lane t = 0 ∧ block t = c/2*2 ∧
    ∃ b v, H.X.ev g = .own t (t,pos t (Forward.atTake D t)) 3
      (.acc ⟨Alloc.cells (block t) ++ Alloc.cells (block t+1),.rmw .weak (.alloc b 16) none v⟩)

def FreeCells (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c : Nat) (f : H.E) : Prop :=
  ∃ t : S.Thread, Active D t ∧ warp t = 12 ∧ lane t = 0 ∧ block t = c ∧
    ∃ v, H.X.ev f = .own t (t,pos t (Forward.atFree D t)) 2
      (.acc ⟨Alloc.cells (block t),.rmw .weak (.dealloc (block t%2) 0 16) none v⟩)

end Lachesis.Backward.Main.Tensor
