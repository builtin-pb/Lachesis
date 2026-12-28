import Kernels.FA4SplitContext.InputPhaseRest
import Kernels.FA4SplitContext.InputPhaseKV
import Kernels.FA4SplitContext.InputPhaseFeed
import Kernels.FA4SplitContext.InputPhaseFinal
import Kernels.FA4SplitContext.InputPhaseLoader
import Kernels.FA4SplitContext.InputPhaseUnusedSource

/-! # Every update of a low shared barrier is defined and inside its phase window -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x o : Nat} {e : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H)
include F D G R U C K

private theorem classified (ok : Low.slot o) (arr : Low.Sender H x o e) : Window.Valid H e := by
  rcases ok with ⟨al,small|rfl|rfl⟩
  · rcases lt_or_ge o 16 with q|q
    · rw [show o=8*(o/8) by omega] at arr
      exact Window.query F D G R U (by omega) arr
    rcases lt_or_ge o 32 with b|b
    · rw [show o=16+8*((o-16)/8) by omega] at arr
      exact Window.back F D G R (by omega) arr
    rcases lt_or_ge o 64 with k|k
    · rw [show o=KV.atWord ((o-32)/8) true by change o=32+8*((o-32)/8%4);omega] at arr
      exact Window.kv F D G R U (by omega) arr
    rcases lt_or_ge o 96 with v|v
    · rw [show o=KV.atWord ((o-64)/8) false by change o=64+8*((o-64)/8%4);omega] at arr
      exact Window.kv F D G R U (by omega) arr
    rcases lt_or_ge o 112 with score|score
    · rw [show o=96+8*((o-96)/8) by omega] at arr
      exact Window.feed F D G R C K .score (by omega) arr
    rcases lt_or_ge o 128 with lower|lower
    · rw [show o=112+8*((o-112)/8) by omega] at arr
      exact Window.feed F D G R C K .lower (by omega) arr
    rcases lt_or_ge o 144 with upper|upper
    · rw [show o=128+8*((o-128)/8) by omega] at arr
      exact Window.feed F D G R C K .upper (by omega) arr
    rcases lt_or_ge o 208 with mid|mid
    · by_cases gap : o<160 ∨ 176≤o
      · exact (Window.Unused.impossible F upper mid gap arr).elim
      rw [show o=160+8*((o-160)/8) by omega] at arr
      exact Window.final F D G R (by omega) arr
    rw [show o=208+8*((o-208)/8) by omega] at arr
    exact Window.bell F C K (by omega) arr
  · exact Window.credit F D G R K arr
  exact Window.loader F D G R arr

theorem sender_defined (ok : Low.slot o) (arr : Low.Sender H x o e) :
    ∀ y ∈ H.X.acc? e, y.2.defined :=
  (classified F D G R U C K ok arr).1

theorem phase (ok : Low.slot o) (arr : Low.Sender H x o e) (pos : (H.X.rv e).phase ≥ 1) :
    ∃ w, (∃ y ∈ H.X.acc? w, y.2.query ∧ y.2.answers) ∧ H.X.SameFp w e ∧
      (H.X.rv w).phase = (H.X.rv e).phase ∧ H.X.BaseOrBefore w e ∧
      ¬∃ s l f, H.X.rf s l w ∧ ¬H.X.Reads f ∧ H.X.co s f ∧ H.X.co f e :=
  (classified F D G R U C K ok arr).2 pos

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.sender_defined
#print axioms Lachesis.FA4SplitContext.Tile.Input.phase
