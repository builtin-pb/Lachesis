import Kernels.FA4Backward.Main.HeaderExclude
import Kernels.FA4Backward.Main.ComputeExcludeRun
import Kernels.FA4Backward.Main.LoadExclude
import Kernels.FA4Backward.Main.IssuerExclude

/-! # The ordinary actions leave both handle words and barrier five alone -/

namespace Lachesis.Backward.Main
open Front Setup Script Handle

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Act}

theorem Basic.outside (h : Active D t) (b : Basic D t a) : Outside t a := by
  cases b with
  | start => exact fixed_outside (by simp [Avoid,Entry.start,Ev.fp])
  | exit => exact exit_outside
  | elect => exact elect_outside
  | broadcast => exact broadcast_outside
  | fence => exact fence_outside
  | seed sep => exact seed_outside (Init.separated sep)
  | send => exact send_outside h
  | recv => exact recv_outside h
  | first => exact first_outside
  | bar ne => exact bar_outside ne
  | poll sep => exact poll_outside (Init.separated sep)
  | signal sep => exact signal_outside (Init.separated sep)
  | report sep =>
    rintro m r ⟨⟨u,rfl⟩,_⟩
    refine ⟨by simp [reported,Ev.fp],?_⟩
    intro st hs
    simp only [reported,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    all_goals
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact shared_outside (Init.separated sep)
  | tcWait => exact tcWait_outside
  | warpBarrier => exact warpBarrier_outside
  | tcLoad => exact tcLoad_outside
  | tcStore => exact tcStore_outside
  | store4 low => exact store4_outside (by omega)
  | stats => exact Compute.Stats.action_outside
  | peer => exact Compute.copy_outside
  | commit => exact commit_outside
  | wait => exact wait_outside
  | score ha hb => exact Issuer.score_mma_outside h (by omega) (by omega)
  | kv ho => exact Issuer.kv_mma_outside h (by omega)
  | dq => exact Issuer.dq_mma_outside h
  | tile v low sep => exact tile_outside v (by omega) (Init.separated sep)
  | bulk _ _ low sep => exact bulk_outside (by omega) (Init.separated sep)

theorem Compute.outside (h : Active D t) (a : Act) (ha : a ∈ between D t) : Outside t a :=
  append_outside (fun b hb => (before_basic (D:=D) b hb).outside h) (append_outside
    (fun b hb => (iterations_basic b hb).outside h) Final.outside) a ha

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Basic.outside
