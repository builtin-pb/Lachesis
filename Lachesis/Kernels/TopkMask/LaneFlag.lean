import Kernels.TopkMask.ResetTape

/-! # The optional final barrier

Only the final clearing step can make two threads of a CTA differ in
their number of meetings after they have used all the same k's. The
obligation compares *executed* flag loads, never speculative ones.
-/

namespace Lachesis.TopkMask.History
open Front
variable {S : Launches}

def UniformFlag (H : History S) : Prop :=
  ∀ {t u : S.Thread} {i j : Nat} {a b : H.E} {x y : Told × Pick},
    t.1 = u.1 → t.2.1.val = u.2.1.val →
    H.X.ev a = .own t (t,i) 0 (.acc ⟨Reset.flag t,.read .weak .ret (x.1.own 0)⟩) →
    H.X.ev b = .own u (u,j) 0 (.acc ⟨Reset.flag u,.read .weak .ret (y.1.own 0)⟩) →
    (H.runs t)[i]? = some (Action.reads [Reset.flag t] x.1) →
    (H.runs u)[j]? = some (Action.reads [Reset.flag u] y.1) →
    Reset.clears x → Reset.clears y

end Lachesis.TopkMask.History
