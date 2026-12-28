import Kernels.FA4SplitContext.MatrixTensorTrack
import Kernels.FA4SplitContext.SoftTensorRule

/-! # Matching from an agreed load to its first load wait

The return value itself need not be known during this interval. Agreement
on the issue fixes the sequence of meeting sites up to the wait. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow

def SameWait {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
    (H : History c S p f a) : Prop :=
  ∀ {t u : S.Thread}, t.1.val=1 → u.1.val=1 → u.2.1.val=t.2.1.val →
    u.2.2.val/32=t.2.2.val/32 →
    ∀ {i j v w m n k l d h pc addr stop ins ys zs qs o r},
    (H.runs t)[i]? = some r → Load r →
    ownAt H.runs t i 1 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins) →
    ownAt H.runs u v k l = some (.meet ((S.prog.env u).meet full m) ⟨pc,addr⟩ ys) →
    i < j → (∀ j', i < j' → j' < j → ¬End H t j') →
    lineAt stop = (none,.tcWait false) →
    ownAt H.runs t j 0 0 = some (.meet ((S.prog.env t).meet full n) ⟨stop,0⟩ zs) →
    ownAt H.runs u w d h = some (.meet ((S.prog.env u).meet full n) o qs) →
    o.site = stop

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
