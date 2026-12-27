import Kernels.SparseAttention.MemoryCell
import Kernels.SparseAttention.MemoryIndex

/-! # Every issued Tensor Memory access in a performed prefix -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x : Option AsyncOperand} {b : Bool} {r : Rec} {s : Cursor}
    {c h z i j p I w n a : Nat} {e : H.E}

private theorem row (hw : wp t < 4)
    (hit : Loc.cell c h z ∈ ((List.range n).map fun j => Loc.cell t.1 t.2 (a+j))) :
    c = t.1.val ∧ h < 128 ∧ t.2.val = h ∧ a ≤ z ∧ z < a+n := by
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
  rw [List.mem_range] at hj
  obtain ⟨e1,e2,e3⟩ := Loc.cell.inj eq
  unfold wp at hw
  omega

theorem Lane.cell (hw : wp t < 4) (site : Lane t w I s r)
    (hit : Piece r (.cell c h z) x b) : Identified t w p I c h z s r x b := by
  cases site with
  | score hj hv ev =>
    obtain ⟨mem,rfl,rfl⟩ := hit.tcRead ev
    obtain ⟨cta,lo,whr,inside⟩ := row hw mem
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    exact ⟨cta,lo,_,_,rfl,.fetch hw whr hj hv inside⟩
  | prob _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | scaleIn hj nz hu ev =>
    obtain ⟨mem,rfl,rfl⟩ := hit.tcRead ev
    obtain ⟨cta,lo,whr,inside⟩ := row hw mem
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    exact ⟨cta,lo,_,_,rfl,.scaleIn hw whr hj nz hu inside⟩
  | scaleOut hj nz hu _ ev =>
    obtain ⟨mem,rfl,rfl⟩ := hit.tcStore ev
    obtain ⟨cta,lo,whr,inside⟩ := row hw mem
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact ⟨cta,lo,_,_,rfl,.scaleOut hw whr hj nz hu inside⟩
  | finalIn ha ev =>
    obtain ⟨mem,rfl,rfl⟩ := hit.tcRead ev
    obtain ⟨cta,lo,whr,inside⟩ := row hw mem
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    exact ⟨cta,lo,_,_,rfl,.finalIn hw whr ha inside⟩
  | finalOut _ _ _ _ _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | send _ _ _ _ ev => exact (hit.noSend ev).elim

structure Tensor (H : History k d) (e : H.E) (t : Thread k) (i w p I h z : Nat)
    (s : Cursor) (op : AsyncOp) (x : Option AsyncOperand) (b : Bool) : Prop where
  visit : Visit k t.1 0 0 (tasks k H.runs t.1) w p I
  body : UnitOf H e t i op x b
  site : Cell t w p I h z s op x b
  prior : Prior H t i s
  enter : Entered H t i s
  issue : ∃ r, (H.runs t)[i]? = some r ∧ Cursor.isIssue r = true
  one : ∃ r, (H.runs t)[i]? = some r ∧ r.own[0]? = some [.issue op]

theorem tensor (clock : Bank.Clock H) (hit : H.X.In e (.cell c h z))
    (issued : H.X.issueOf e ≠ none) :
    ∃ t : Thread k, ∃ i w p I s op x b, c = t.1.val ∧ h < 128 ∧ Tensor H e t i w p I h z s op x b := by
  obtain ⟨t,i,r,s,tick,at_⟩ := actualUnit clock hit issued
  obtain ⟨x,b,mem⟩ := at_.occurs.member at_.recd hit issued
  have shape : ∃ w p I, Visit k t.1 0 0 (tasks k H.runs t.1) w p I ∧
      Identified t w p I c h z s r x b := by
    rcases at_.site with ⟨hw,el,w,p,I,v,site⟩|
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨hw,_,w,p,I,v,site⟩
    · exact ⟨w,p,I,v,site.cell ⟨hw,el⟩ mem.piece⟩
    · exact (mem.piece.noGather ev).elim
    · exact (mem.piece.noRotary ev).elim
    · exact ⟨w,p,I,v,site.cell hw mem.piece⟩
  obtain ⟨w,p,I,v,cta,lo,op,tail,shape,site⟩ := shape
  exact ⟨t,i,w,p,I,s,op,x,b,cta,lo,v,mem.fromIssue shape,site,at_.prior,at_.enter,
    ⟨r,at_.recd,by rw [Cursor.isIssue,shape]⟩,r,at_.recd,by simp only [shape,List.getElem?_cons_zero]⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.tensor
