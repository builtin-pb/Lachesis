import Kernels.AllReduce.Slot.Bodies
import Kernels.AllReduce.CountLoads

/-! # Every active slot operation of a push thread -/

namespace Lachesis.AllReduce.History.Buffers
open Front Push
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {i : Nat} {rc : Record}

theorem given_at (hp : t.1.val%16 < 8)
    (live : ∃ y k x, H.X.ev y = .own t (t,i) k x) (lt : pushRead (S:=S) C t + 1 < i) :
    (B.worker t hp).Given (t.1.val/16) := by
  obtain ⟨y,k,x,event⟩ := live
  obtain ⟨first,lengths⟩ := A.push_values hp event lt
  refine ⟨H.contract.row_at t.1,?_,?_⟩
  · simp only [worker,B.turn]
    exact first
  · simp only [worker,B.lengths]
    exact lengths

theorem past_grid (lt : pushRead (S:=S) C t + 1 < i) : entry t.1.val+11 < i := by
  unfold pushRead Push.afterFence at lt
  dsimp only at lt
  split at lt <;> omega

theorem payload_given {hp : t.1.val%16 < 8}
    (given : (B.worker t hp).Given (t.1.val/16))
    (mem : (i,rc) ∈ (B.plan t hp).payload) : B.Only t i rc := by
  have lt : pushRead (S:=S) C t + 1 < i := (B.plan t hp).late mem
  have grid := past_grid lt
  unfold Plan.payload at mem
  simp only [List.mem_append] at mem
  rcases mem with ((send|first)|sum)|second
  · have hit := List.mem_singleton.mp ((congrArg (fun rs : Actions => (i,rc) ∈ rs) (B.shard given)).mp send)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
    exact B.unicast hp grid rfl _
  · exact B.erase hp grid given false first
  · exact B.summing given grid sum
  · exact B.erase hp grid given true second

theorem only_push (hp : t.1.val%16 < 8)
    (live : ∃ y k x, H.X.ev y = .own t (t,i) k x)
    (mem : (i,rc) ∈ (B.plan t hp).payload) : B.Only t i rc := by
  have lt : pushRead (S:=S) C t + 1 < i := (B.plan t hp).late mem
  exact B.payload_given (B.given_at hp live lt) mem

end Lachesis.AllReduce.History.Buffers
