import Kernels.SparseAttention.BankFencePath
import Kernels.SparseAttention.MemoryReceipt

/-! # Fences at all producer and consumer handoffs -/

namespace Lachesis.SparseAttention.Memory
open Front Fences

variable {k : KLaunch} {d : KDecoded} {H : History k d}

theorem Order.fences (O : Order H) : Fences H where
  release hw offset tick lt he := by
    have seen := between O.clock (.inl hw) tick (by unfold Bank.Cell; omega) lt he
    rcases offset with rfl|rfl|rfl|rfl
    · cases seen with | cons lo hi ev _ => exact ⟨_,_,lo,hi,ev⟩
    · cases seen with | cons lo hi ev _ => exact ⟨_,_,lo,hi,ev⟩
    · cases seen with
      | cons lo _ _ tail =>
        cases tail with | cons lo' hi ev _ => exact ⟨_,_,by omega,hi,ev⟩
    · cases seen with | cons lo hi ev _ => exact ⟨_,_,lo,hi,ev⟩
  issuer hw tick lt he := by
    have seen := between O.clock (.inl hw) tick ⟨by decide,by decide⟩ lt he
    cases seen with
    | cons lo _ proxy tail =>
      cases tail with
      | cons low _ _ rest =>
        cases rest with
        | cons low' hi after _ => exact ⟨_,_,_,_,lo,by omega,hi,proxy,after⟩
  reported hw tick := by
    obtain ⟨_,_,_,_,x,path,hr,node,tick⟩ := tick
    cases (Fences.Checks.program (.inr hw)).suffix path with
    | step signal _ _ =>
      exact ⟨_,hr,signal (by rw [tick]; rfl) _ _ _ _ node.2.2.2⟩
  rotary hw offset tick lt he := by
    have seen := between O.clock (.inr hw) tick (by unfold Bank.Cell; omega) lt he
    rcases offset with rfl|rfl <;>
      cases seen with | cons lo hi ev _ => exact ⟨_,_,lo,hi,ev⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.fences
