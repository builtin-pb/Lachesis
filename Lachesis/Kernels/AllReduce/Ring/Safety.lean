import Kernels.AllReduce.Ring.Complete
import Kernels.AllReduce.TensorSafety

/-! # No race or uninitialized source at any buffer byte -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (B : H.Slots)
    {r b : Nat} {e : H.E}

private theorem containing (r : Nat) (hb : b < 3*C.size) :
    ∃ a < 3*C.size, a%4 = 0 ∧ byte r b ∈ globalBytes r a 4 := by
  refine ⟨b-b%4,by omega,by omega,globalBytes.mem.mpr ⟨b%4,by omega,?_⟩⟩
  rw [show b - b%4 + b%4 = b by omega]
  rfl

include B

theorem no_uninitialized (hr : r < 8) (hb : b < 3*C.size)
    (wr : H.X.Writes e) (hit : H.X.In e (byte r b)) :
    ∃ v, H.X.wv e = .num v := by
  by_cases ini : H.X.IsInit e
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (H.contract.empty r hr b hb).1
    exact ⟨v.val,(Tensors.initial ini hit hv).2⟩
  obtain ⟨a,ha,al,hl⟩ := containing r hb
  obtain ⟨_,hw⟩ := B.writes hr ha al e _ hl wr hit ini
  obtain ⟨-,-,-,v,-,val⟩ := (B.good hr ha al).store hw
  exact ⟨v,val⟩

theorem safe (hr : r < 8) (hb : b < 3*C.size) :
    ¬H.X.RaceAt (byte r b) ∧ H.X.FedAt (byte r b) := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,lx,ly,-,weak,-⟩
    obtain ⟨a,ha,al,hl⟩ := containing r hb
    exact weak ((B.good hr ha al).strong x y
      (B.uses hr ha al hl (.inr wx) nx lx) (B.uses hr ha al hl my ny ly)).atomic
  · intro x y _ _ _ _ wr hit
    exact .inl (B.no_uninitialized hr hb wr hit)

/-- For a vector component, a scalar test or the read half of a clear. -/
theorem num (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0)
    (rd : H.X.Reads e) (fp : H.X.fp e = globalBytes r b 4) :
    ∃ v < 2^32, H.X.rv e = .num v := by
  have plain (w l) (rf : H.X.rf w l e) : (H.X.wv w).obj = false := by
    obtain ⟨wr,-,wl,el⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,fp] at el
    obtain ⟨i,hi,rfl⟩ := globalBytes.mem.mp el
    have := H.contract.room.2.1
    obtain ⟨_,eq⟩ := B.no_uninitialized hr (b := b+i) (by omega) wr wl
    rw [eq]
    rfl
  obtain ⟨v,hv⟩ := (H.ok.wf.rv_wf e rd).number plain
  have bound := H.ok.rv_num_lt rd hv
  rw [fp,width_sum (globalBytes.eight H.graph),globalBytes.length] at bound
  exact ⟨v,bound,hv⟩

end Lachesis.AllReduce.History.Slots
