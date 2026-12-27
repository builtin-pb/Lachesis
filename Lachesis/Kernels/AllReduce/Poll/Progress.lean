import Kernels.AllReduce.Poll.Posted
import Kernels.AllReduce.OrderHangWait

/-! # No slot wait can block in the first unfinished round -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} {σ : Stall S C} {k : Nat}

theorem Round.slot (ρ : σ.Round k) (B : σ.H.Slots) (sent : σ.Posted B k)
    {j r b s a : Nat} {t : S.Thread} (owner : t.1.val/8 = k) (hr : r < 8)
    (u : Route C j r b s a t.1.val) {e : σ.E} (pending : σ.X.WaitsAt σ.D e) {q z sem v}
    (he : σ.X.ev e = .own t q z (.acc ⟨heapBytes t.1.val r b 4,
      .read sem (.wait (.cmp .eq 32 false (2^31) true)) v⟩)) : False := by
  have waiting : σ.Waiting t e := ⟨pending,by simp [thOf,he]⟩
  have absent : ∀ q k w, σ.H.X.ev w ≠ .own t q k .exit :=
    fun q k w hw => σ.waiting waiting ⟨q,k,w,hw⟩
  obtain ⟨p,hp⟩ := ρ.sent sent owner hr u
  obtain ⟨hb,al⟩ := u.bounds σ.hc
  have at_ := u.receiver
  unfold push norm at at_
  have last := B.latest hr hb al hp (t:=t) (by omega) (by omega) absent
  have fp : σ.X.fp e = (B.word r b).fp := by
    rw [fp_own he]
    exact heapBytes.mapped ((σ.H.contract.call t.1).buffers_at (σ.H.admits t.1) hr).memory
  exact (B.good hr hb al).not_blocked σ.ok (B.drift hr) hp last he (by decide) fp
    (ρ.blocked t owner e waiting)

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.Round.slot
