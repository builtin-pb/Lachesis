import Kernels.SparseAttention.GrantCoverage
import Kernels.SparseAttention.GrantLast
import Kernels.SparseAttention.MemoryBridge
import Kernels.SparseAttention.MemoryPhase

/-! # The last product commit of a row covers all matrix operations of that row -/

namespace Lachesis.SparseAttention.Grant
open Front Progress Exec Memory

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s : Thread k}
    {i w p I h z c n : Nat} {e y : H.E} {S : Cursor} {op : AsyncOp}
    {x : Option AsyncOperand} {b : Bool}

private theorem final (h : Issuer s) (z : Job) :
    Pulse s z (give (time (z.endTile k)+11)
      (229464+8*((z.endTile k-1)%3)) ((z.endTile k-1)/3) 0) := by
  have bound := two_le_tiles k z.r
  have u := Pulse.pvDone (z := z) (j := tiles k z.r-1) h (by omega)
  rw [Job.pv,ite_eq_left (by omega),show z.I+(tiles k z.r-1)=z.endTile k-1 by
    unfold Job.endTile; omega,show z.endTile k-1+1=z.endTile k by unfold Job.endTile; omega] at u
  exact u

private theorem commit (O : Order H) (free : Edge H c y true)
    (block : s.1.val = c) (hw : Issuer s)
    (tensor : Tensor H e s i w p I h z S op x b) (hit : H.X.In e (.cell c h z))
    (done : op.committed = true)
    (first : Stamp H s S n) (le : n < time (I+tiles k w)+11) : H.X.BaseCause e y := by
  cases free with
  | @free t l m u _ r hc hw' _ hr shape _ he =>
    have hf : Free r := by rcases shape with rfl|rfl <;> exact ⟨_,_,rfl⟩
    have same : s.1 = t.1 := Fin.ext (block.trans hc.symm)
    let A : Job := ⟨w,p,I⟩
    have ha : A ∈ work k H.runs s.1 := on_route tensor.visit
    obtain ⟨j,lt,tick⟩ := coverage O.clock hw' (z := A) (by rw [← same]; exact ha)
      hr (H.past_of he) hf
    obtain ⟨q,v,hq⟩ := wait_of O.clock tick he lt
    obtain ⟨a,hu,ei⟩ := tensor.body.head
    have give := final hw A
    obtain ⟨g,_,signal,_,tag,ea,es,sync⟩ := O.commit same (by omega) ha give tick hq
    have cell : Bank.Cell (229464+8*((A.endTile k-1)%3)) := by unfold Bank.Cell; omega
    have ig : i < g := lt_of_le_of_ne (first.until O.clock tensor.prior tag cell ha give le)
      (tensor.diff ea (by rintro rfl; cases done))
    have reported := Exec.Issued.reported (x := e) (i := a) (a := op) (s := signal)
      ⟨ei,by rw [asyncOp,hu]⟩ (tensor.plain O.clock hit) done (H.po hu ea (.inl ig))
      (by rw [asyncOp,ea]) (by rw [issueOf,es])
    have path := sync.base (by rintro ⟨_,_,_,_,h⟩; rw [es] at h; cases h)
      (not_restrictedFence_acc hq)
    have end_ : H.X.CausalPo q y := ⟨H.po hq he (.inl lt),allocator_read hq,
      .inr (.inr (.inr (by rw [allocator_acc he,tcgen05,he])))⟩
    exact reported.reach.path (path.trans end_.base)


theorem returned_cell (O : Order H) (free : Edge H c y true)
    (block : s.1.val = c)
    (tensor : Tensor H e s i w p I h z S op x b) (hit : H.X.In e (.cell c h z)) :
    H.X.BaseCause e y := by
  obtain ⟨_,head,unit⟩ := tensor.body.head
  have v := tensor.visit
  have plain := tensor.plain O.clock hit
  cases tensor.site with
  | @copy j hw _ _ =>
    refine commit O free block hw tensor hit rfl (.query hw v) ?_
    have := two_le_tiles k w
    have upper := (query_time (I := I) (i := j)).2
    unfold time at *
    omega
  | @query i j hw hj hi _ | @score i j _ _ hw hj hi _ _ =>
    refine commit O free block hw tensor hit rfl (.score hw v hj hi) ?_
    have upper := (score_time (I := I+j) hi).2
    unfold time at *
    omega
  | @product i j _ _ _ hw hj _ _ _ _ =>
    refine commit O free block hw tensor hit rfl (.product hw v hj) ?_
    simp only [Job.pv,time]
    split <;> omega
  | fetch hw | scaleIn hw | finalIn hw => exact released (b := false) free block hw head unit plain
  | scaleOut hw => exact released (b := true) free block hw head unit plain

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.returned_cell
