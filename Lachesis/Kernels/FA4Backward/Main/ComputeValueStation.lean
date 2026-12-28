import Kernels.FA4Backward.Main.ComputeValueCover
import Kernels.FA4Backward.Main.ComputeValueIdentified
import Kernels.FA4Backward.Main.ComputeValueNotice

/-! # Identifying operands on the recorded product stream -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem pairing (h : Elected D H t b) (hj : j < 2) (rank : block t+j = c) :
    Pairing D t c := ⟨h.selected,by have := h.even; omega⟩

theorem issued_op {u : Told} {v : Pick}
    (hr : (H.runs t)[n]? = some (p.record u v))
    (issued : Product.Work H t n op e) : p.x.issue = op := by
  obtain ⟨o,ev,_⟩ := issued
  obtain ⟨m,j,eq,hj⟩ := H.own ev
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  rcases j with _|_|j <;> simp [ownAt,hr,Product.record] at hj
  all_goals exact hj

theorem station (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (kind : Kind D t k p slot)
    (issued : Product.Work H t (b (site D t k)) op e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (some 1,.cell c r d)) :
    ∃ u v, (H.runs t)[pos t (site D t k)]? = some (p.record u v) ∧
      Data D H pos c r d e t (site D t k) p.x.issue ∧ r < 128 ∧
      Component H e p.x slot d ∧ Pairing D t c := by
  obtain ⟨_,index⟩ := h.index
  have eq := align_work path hc h.active index issued
  obtain ⟨ready,packed,atK⟩ := kind.facts h.active h.even h.elect
  obtain ⟨u,v,hr⟩ := h.record atK
  obtain rfl : op = p.x.issue := (issued_op hr issued).symm
  have ret := from_work path hc h.active index issued mem hit
  obtain ⟨o,own,unit⟩ := issued
  have visit : Visit H e (some 1,.cell c r d) := ⟨ret.touch.ordinary,mem,hit⟩
  obtain ⟨_,_,_,_,⟨j,hj,rank⟩,row,part⟩ :=
    mma h.active hr ⟨o,0,_,own,.inr unit⟩ visit ready.layout packed
  exact ⟨u,v,eq ▸ hr,ret,row,part,pairing h hj rank⟩

theorem ordinary_mma (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (step : Destination D t z k)
    (issued : Product.Work H t (b (site D t k)) op e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (some 1,.cell c r d))
    (target : z ≤ d ∨ H.X.Writes e) :
    Matrix D H pos t c r d e z k ∧ Pairing D t c := by
  obtain ⟨p,slot,kind,rfl⟩ := realization step
  obtain ⟨u,v,hr,act,row,part,root⟩ := station path hc h kind issued mem hit
  rcases part with ⟨rw,lo,hi⟩|⟨rd,_,z,rfl,_,high⟩
  · exact ⟨make_matrix kind hr row rw lo hi act,root⟩
  have lo := target.resolve_right (act.payload.2.2 rd)
  cases kind with
  | key _ hi => change 384 ≤ d at lo; omega
  | value _ hi => change 128 ≤ d at lo; omega

theorem known_op (h : Elected D H t b) (step : Destination D t z k)
    (issued : Product.Work H t (b (site D t k)) op e) :
    issueAt z = op ∧ Old H t (b (site D t k)) op e := by
  obtain ⟨p,slot,kind,rfl⟩ := realization step
  obtain ⟨u,v,hr⟩ := h.record (kind.facts h.active h.even h.elect).2.2
  have eq := issued_op hr issued
  exact ⟨kind.op.symm.trans eq,_,le_rfl,p,u,v,hr,eq,eq.symm ▸ issued⟩

theorem written_in (h : Elected D H t b) (step : Destination D t z k)
    (issued : Product.Work H t (b (site D t k)) op e)
    (wr : H.X.Writes e) (hit : H.X.In e l) : CellPlace l := by
  obtain ⟨p,slot,kind,_⟩ := realization step
  obtain ⟨u,v,hr⟩ := h.record (kind.facts h.active h.even h.elect).2.2
  rw [← issued_op hr issued] at issued
  obtain ⟨j,atJ⟩ := (issued.write h.active hr wr hit).2.2
  exact dest_cells h.active _ atJ

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.ordinary_mma
#print axioms Lachesis.Backward.Main.Tensor.known_op
#print axioms Lachesis.Backward.Main.Tensor.written_in
