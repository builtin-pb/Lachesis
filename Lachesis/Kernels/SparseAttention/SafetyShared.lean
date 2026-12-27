import Kernels.SparseAttention.SafetyOrder
import Kernels.SparseAttention.MemoryInputRank
import Kernels.SparseAttention.GrantRead
import Kernels.SparseAttention.MaskSecure
import Kernels.SparseAttention.ReplyArray
import Kernels.SparseAttention.PhaseWindow
import Kernels.SparseAttention.SharedOPeerSafe
import Kernels.SparseAttention.StartPath

/-! # All shared bytes, with the phase proof at the same locations -/
namespace Lachesis.SparseAttention.History
open Front Memory

variable {k : KLaunch} {d : KDecoded} {H : History k d} {e : H.E} {c p : Nat} {l : Loc}

private theorem ordinary (h : Payload H c e) (up : H.X.mbUpdate e) : False :=
  Bool.false_ne_true (h.data.1.symm.trans (H.updating up).2.2)

theorem shared (he : (k.prog d).Executes H.runs H.X) (ni : ¬H.X.IsInit e)
    (hm : H.X.IsMemOp e) (hit : H.X.In e (sm c p)) :
    Secure H (sm c p) ((k.prog d).Complete H.runs) ∧
    (H.X.mbUpdate e → 1 ≤ (H.X.rv e).phase → H.Queried e) := by
  have O := H.order
  have C := H.started.clock
  by_cases early : p < 204800
  · exact ⟨O.shared he early,fun up => (ordinary (O.payload he early ni hm hit) up).elim⟩
  by_cases peer : Soft.PeerByte p
  · exact ⟨Panel.peer_secure O.clock peer,
      fun up => (ordinary (Panel.peer_payload O.clock peer ni hm hit) up).elim⟩
  unfold Soft.PeerByte at peer
  by_cases pub : p < 229376
  · have lo : 221184 ≤ p := by omega
    exact ⟨Publication.secure O lo pub,
      fun up => (ordinary (Publication.payload O lo pub ni hm hit) up).elim⟩
  by_cases masked : p < 229400
  · have hp : Bank.Mask p := ⟨by omega,masked⟩
    exact ⟨MaskRole.secure O he hp,fun up => (ordinary (MaskRole.payload hp ni hm hit) up).elim⟩
  by_cases pipe : p < 229624
  · have hp : Bank.Cell p := ⟨by omega,pipe⟩
    exact ⟨O.clock.protect hp ni hm hit,O.clock.queried hp hit⟩
  by_cases ack : p < 229640
  · obtain ⟨b,hb⟩ : ∃ b : Bool, CLC.offset b ≤ p ∧ p < CLC.offset b + 8 := by
      by_cases low : p < 229632
      · exact ⟨false,by simp [CLC.offset]; omega⟩
      exact ⟨true,by simp [CLC.offset]; omega⟩
    exact ⟨C.protected_word hb,C.queried hb hit⟩
  obtain ⟨_,_,_,_,_,packet,_,touch⟩ := Bank.accessible ni hm hit
  have range := packet.used touch
  unfold Bank.Used at range
  by_cases low : p < 229664
  · have hp : 229648 ≤ p ∧ p < 229652 := by omega
    exact ⟨Grant.Handle.secure he hp,fun up => (Grant.Handle.phase hp ni hit up).elim⟩
  have hp : 230688 ≤ p ∧ p < 230704 := by omega
  exact ⟨sharedSecure (C.array hp) (C.payload hp),
    fun up => (ordinary (C.payload hp ni hm hit) up).elim⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.shared
