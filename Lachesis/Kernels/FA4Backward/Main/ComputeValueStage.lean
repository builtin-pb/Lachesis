import Kernels.FA4Backward.Main.ComputeValueReturns
import Kernels.FA4Backward.Main.ComputeValueEdges

/-! # The S and dP tensor reads, and the P and dS writes, by column -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Issuer
open private statBase from Kernels.FA4Backward.Main.ComputeValueAcks
open private Producer.tensor_record from Kernels.FA4Backward.Main.ComputeValueWrites

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {p : Producer D} {d : Nat} {w : H.E}

theorem scoreBorder (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (placed : ∀ p, C.Placed p) : C.ScoreBorder := by
  intro p t b h j hj rank hi d hd
  obtain ⟨_,g,index,atTurn⟩ := placed p
  rw [atTurn,statBase]
  have step := Tensor.stat_intro hi hd
  apply Tensor.receives path hc h step p.active index
  intro e data rd
  have group := group_bound p.t
  have col := p.col
  refine .fetch (u:=p.t) (i:=p.i) (x:=d) (g:=p.g)
    ⟨data,⟨p.lo,p.hi⟩,p.turn,hd,p.half,rfl,by omega,?_,?_,rd⟩ <;>
    unfold Producer.column <;> omega

theorem stored (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (placed : C.Placed p) (hd : d < 2)
    (issued : Product.Work H p.t (C.pos p (p.tensorSite d)) .tcSt w)
    (wr : H.X.Writes w)
    (hit : H.X.In w (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))) :
    Tensor.Put D H pos p.t (block p.t) (tid p.t%128) (256*d+p.column/2) w p.i d p.g := by
  obtain ⟨_,g,index,atTurn⟩ := placed
  obtain ⟨m,seen⟩ := C.present p
  obtain ⟨width,pc,u,hr⟩ := Producer.tensor_record p (C.valid p) m hd
  have actual := seen _ _ hr
  rw [atTurn,statBase] at issued actual
  have data := Tensor.from_work path hc p.active index issued (.inr wr) hit
  rw [Tensor.align_work path hc p.active index issued] at actual
  have col := p.col
  refine ⟨data,⟨p.lo,p.hi⟩,p.turn,hd,p.half,rfl,rfl,?_,?_,wr,width,pc,u,_,actual⟩ <;>
    unfold writeCol Producer.column <;> omega

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.scoreBorder
#print axioms Lachesis.Backward.Main.Compute.Logged.stored
