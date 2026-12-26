import Kernels.MegaMoeEightGpus.Init
import Kernels.MegaMoeEightGpus.BufAt
import Kernels.MegaMoeEightGpus.BarX
import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.Parts
import Kernels.MegaMoeEightGpus.Heap
import Kernels.MegaMoeEightGpus.RanksTold
import Kernels.MegaMoeEightGpus.BetweenKnown
import Kernels.MegaMoeEightGpus.PutA
import Kernels.MegaMoeEightGpus.Farewell
import Kernels.MegaMoeEightGpus.Once
import Kernels.MegaMoeEightGpus.Const

/-! # Who writes the words at 768 -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

theorem counts_put : (siteL.all fun x => Nat.ble x.2.2.2 768 || Nat.ble 3840 x.2.2.1 || [332, 368, 405, 791, 794, 797].any fun p => Nat.beq p x.1) = true := by decide +kernel

namespace World
/-- **Who writes the 384 words at 768** of the rank's own buffer: the three adds (332, 368, 405), and block 0's clears behind the farewell (791, 794, 797). -/
theorem counts_write {e : W.E} {o : Nat} (hm : W.Mine e) (hw : W.H.Writes e) (hl : W.H.In e (buf k o)) (ho : 768 ≤ o ∧ o < 3840) :
    ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.pc t i ∈ [332, 368, 405, 791, 794, 797] := by
  rcases put_site hm hw W.set.gpu hl with ⟨t, i, j, b, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  · have h4 := List.all_eq_true.1 counts_put x hx
    simp only [Bool.or_eq_true, ble_dec, decide_eq_true_eq, List.any_eq_true, beq_dec] at h4
    rcases h4 with (h4 | h4) | ⟨p, hp, h4⟩
    · omega
    · omega
    · exact ⟨t, i, j, _, L.ev, by rw [← h1, ← h4]; exact hp⟩
  · omega
end World
end Lachesis.MegaMoeEightGpus
