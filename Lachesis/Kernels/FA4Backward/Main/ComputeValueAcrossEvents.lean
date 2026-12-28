import Kernels.FA4Backward.Main.ComputeValueAcrossAlign
import Kernels.FA4Backward.Main.LoadReadRecorded

/-! # The dS store in the log was published at the corresponding action -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Exec Issuer
open FA4Causal (sm spot)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {b : Nat → Nat}
  {i j k q n r c y a : Nat} {w o e f z : H.E} {p : Producer D}

theorem spill_write (path : Load.Evidence D H pos)
    (placed : C.pos = Load.statPos pos) (paid : Exchange.Published D H pos p.t p.i o)
    (own : H.X.ev w = .own p.t (p.t,C.pos p p.spillSite) 0
      (.acc ⟨sharedBytes (block p.t) a 4,.write .weak y⟩)) :
    Exchange.Put D H pos p.t p.i p.g (p.j/8) w := by
  have vec : p.j/8 < 4 := by have := p.col; omega
  rw [placed] at own
  exact ⟨p.active,⟨p.lo,p.hi⟩,p.turn,p.half,vec,⟨_,_,own⟩,paid.record path p.half vec⟩

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.spill_write
