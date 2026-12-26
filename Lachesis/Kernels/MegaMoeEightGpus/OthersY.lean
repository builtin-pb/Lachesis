import Kernels.MegaMoeEightGpus.OthersZ
import Kernels.MegaMoeEightGpus.OwnLastL

/-! # Nobody halts at the wait for the last copies -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat}

namespace World
/-- **Nobody waits for ever for the row of a round of the last copies.** -/
theorem no_5626 (S : W.Stuck) (hpc : W.pc t i = 6060) : ¬W.Rests t i := fun h => by
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨v0, v1, hrc⟩ := last_wait hi hp hpc hv
  have hr := (List.getElem?_eq_getElem hi).trans (congrArg some hrc)
  obtain ⟨e, y, he⟩ := query_there h hr
  have h8 := W.tail_warp hi.le hp (by omega)
  have h16 := W.wp_lt t
  obtain ⟨z, L⟩ := last_rules (i := 2 * (wp t - 8) + trnL W t i % 2) S.told (by omega) he (by omega) rfl
  refine no_lone S.toStopped L hr (last_filled S.told hi hp hpc) (fun hf => ?_) h
  obtain ⟨u, r, a1, x, i0, h1, h2, h3, h4, h5, -, h7⟩ := (hf 0 (by change 0 < 1 + _; omega)).choose_spec
  obtain ⟨jr, y', h8⟩ := h7.hit.root
  have h6 := h.ahead1 (u := u) ⟨Fin.ext h1, by omega⟩ (syncZ 6361 (by simp)) (ev_lt h8).le (past_of h8)
  have h9 : bringL W u r ≤ cnt (W.st u) 6361 r + 1 := by unfold bringL trnL; split <;> omega
  have h10 : trnL W t i = cnt (W.st t) 6361 i := rfl
  omega

end World
end Lachesis.MegaMoeEightGpus
