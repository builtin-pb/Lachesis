import Kernels.SparseAttention.HangSeats
import Kernels.SparseAttention.BankOrder
import Kernels.SparseAttention.BankPlan

/-! # Every occupied seat is a required seat -/

namespace Lachesis.SparseAttention
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j o n p s : Nat} {z : Job}

theorem Progress.Pulse.owes (hz : z ∈ work k H.runs t.1) (h : Pulse t z (give n o p s)) :
    Required k H.runs t.1 o p s := by
  have ht := H.setup.thread t
  cases h with
  | ack hr => exact .inl (CLC.chair_bound hr)
  | issue | announce | rope1 | rope2 => exact .inl (by decide)
  | qLoad _ hu => exact .inl (show _ < 9 by omega)
  | finish hw => exact .inl (show _ < 4 by have := hw.2.1;omega)
  | rotaryFull hw _ => exact .inl (show _ < 64 by omega)
  | drain hw | scored hw _ | pFull hw _ =>
    unfold wp at hw
    exact .inl (show _ < 128 by omega)
  | maskFull _ hl _ => left; unfold baseSeats; split_ifs <;> omega
  | masked hw _ => unfold wp at hw; left; unfold baseSeats; split_ifs <;> omega
  | @box j h v hw hj hh hv =>
    refine .inr ⟨by omega,by omega,z.r,j,⟨_,_,on_job hz,hj,by omega⟩,
      wp t-4,?_,v,hv,rfl⟩
    have := hw.2.1
    omega
  | _ => exact .inl (Nat.lt_of_lt_of_le (Bank.count_pos _) (Bank.count_le _))

theorem Bank.Clock.owes (C : Bank.Clock H) (ha : H.AtTick t i (.arrive o p s)) (ho : Bank.Cell o) :
    Required k H.runs t.1 o p s := by
  obtain ⟨n,r⟩ := C.ranked ha ho
  obtain ⟨z,hz,w⟩ := r.when_
  exact w.owes hz

end Lachesis.SparseAttention
