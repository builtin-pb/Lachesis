import Kernels.FA4Backward.Main.ComputeValueStation
import Kernels.FA4Backward.Main.ComputeValueSurround
import Kernels.FA4Backward.Main.ComputeValueCarryRange

/-! # Tensor hazards outside the accumulator stream -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem Matrix.in_stream (x : Matrix D H pos t c r d f z k)
    (eq : issueAt z = op) : Stream H t op f := by
  obtain ⟨p,_,u,v,h,rfl,hr,_⟩ := x.source
  have src := x.act.work
  rw [← h.op] at src
  exact ⟨_,p,u,v,hr,h.op.trans eq,src⟩

theorem carries (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs) :
    ∀ t b, Elected D H t b → Foreign D H t b := by
  intro t b h z i k pair sz ws w e x y wr rd l hw he f fr hit ni not_stream
  obtain ⟨c,r,d,rfl⟩ := written_in h pair.first x wr hw
  obtain ⟨src,root⟩ := ordinary_mma path hc h pair.first x (.inr wr) hw (.inr wr)
  obtain ⟨dst,_⟩ := ordinary_mma path hc h pair.last y (.inl rd) he (.inl src.lo)
  have eq := (known_op h pair.first x).1
  refine surround path root (.matrix src) (.matrix dst) wr rd fr hit ni ?_ ?_
  · rintro rfl
    exact not_stream (src.in_stream eq)
  intro n candidate lo hi
  cases candidate with
  | matrix m =>
    obtain rfl := same_destination dst rd pair m (by omega) (by omega)
    exact not_stream (m.in_stream eq)
  | put v => exact outside_put dst rd pair v lo hi
  | factor r | query r | fetch r | burst r => exact r.act.payload.2.2 r.reads fr

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.carries
