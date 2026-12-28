import Kernels.FA4SplitContext.SoftReadLookup
import Kernels.FA4SplitContext.CorrChainOrder

/-! # Reuse of a single lane's cell
Every load precedes the probability store that reuses its column.
A later score write cannot feed an earlier probability read. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i m k d v : Nat} {t : S.Thread}
  {A : Book H B x u} {h : Link.Lane x u t} {w z r : H.E} {g : Groups H}

private theorem Store.tag (s : A.Store h j k w) {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hj : j<size B) (hk : k<32) :
    name w=.unit t ((A.script h).pos (atBlock p f t B j+storeIndex (k/16))) 0 (k%16) := by
  obtain ⟨z,ev,unit⟩ := s
  obtain ⟨_,m,eq,issue,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,d,rec,access,key,hr,hy,link,same⟩ := Prog.unit_name hn unit
  cases issue.symm.trans link
  obtain ⟨_,rr,⟨_,len,shape⟩,_⟩ := (A.script h).visit (written hj (u:=k/16) (by omega))
  cases Option.some.inj (rr.symm.trans hr)
  obtain ⟨_,us,rfl,len',entries⟩ := write_cell_shape shape (by simpa [rowCells] using len)
  cases m with
  | succ m => simp at hy
  | zero =>
    change us[d]?=some access at hy
    have hd := (List.getElem?_eq_some_iff.mp hy).1
    have small : d<16 := by simpa [len',rowCells] using hd
    obtain ⟨_,_,found⟩ := entries d _ (row_location small)
    cases Option.some.inj (hy.symm.trans found)
    have eq := congrArg Access.fp same
    simp only [List.cons.injEq,Prod.mk.injEq,Loc.cell.injEq,stripe,stage] at eq
    have := h.group
    rwa [show k%16=d by omega]

theorem Store.unique (s : A.Store h j k w) (a : A.Store h j k z) (hj : j<size B) (hk : k<32) :
    w=z := by
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  exact inj ((s.tag hn hj hk).trans (a.tag hn hj hk).symm)

theorem Store.earlier (s : A.Store h i k z) (a : A.Store h j k w)
    (lt : i<j) (hk : k<32) : H.X.BaseCause z w := by
  obtain ⟨y,iy,ey⟩ := s
  obtain ⟨b,ib,eb⟩ := a
  have bound : storeIndex (k/16) < width f t := by
    have := width_le (t:=t) (f:=f)
    unfold storeIndex; omega
  have prior := (earlier_block (p:=p) (B:=B) lt bound).trans_le
    (Nat.le_add_right _ (storeIndex (k/16)))
  refine Pipe.toBase ⟨y,b,.tcSt,.tcSt,
    ⟨by rw [issueOf,ey],by rw [asyncOp,iy]⟩,⟨by rw [issueOf,eb],by rw [asyncOp,ib]⟩,
    H.po iy ib (.inl ((A.script h).strict prior)),?_,by nofun⟩
  simp [pipes,Exec.operand?,acc?,ey,eb,Op.operand?]

theorem Load.earlier (l : A.Load h j m r) (s : A.Store h i k z)
    (lt : j ≤ i) (hm : m<64) : H.X.BaseCause r z := by
  obtain ⟨y,iy,ey⟩ := l
  obtain ⟨b,ib,eb⟩ := s
  have prior : atBlock p f t B j+sourceIndex j (m/32) <
      atBlock p f t B i+storeIndex (k/16) := by
    rcases lt.eq_or_lt with rfl|lt
    · unfold sourceIndex storeIndex; split <;> omega
    refine (earlier_block lt ?_).trans_le (Nat.le_add_right _ _)
    have := width_le (t:=t) (f:=f)
    unfold sourceIndex; split <;> omega
  refine Pipe.toBase ⟨y,b,.tcLd,.tcSt,
    ⟨by rw [issueOf,ey],by rw [asyncOp,iy]⟩,⟨by rw [issueOf,eb],by rw [asyncOp,ib]⟩,
    H.po iy ib (.inl ((A.script h).strict prior)),?_,by nofun⟩
  simp [pipes,Exec.operand?,acc?,ey,eb,Op.operand?]

theorem before_score (M : Recorded H B x u g) (hk : k<size B) (lt : j<k)
    (hd : d<4) (hv : v<12) : H.X.BaseCause (g.pv j d).left (g.qk k v).write := by
  have a := M.value j (lt.trans hk) d hd
  have p := M.probability j (lt.trans hk) d hd
  have b := M.score k hk v hv
  refine Pipe.toBase ⟨_,_,_,_,⟨?_,a.async⟩,⟨b.issue_write.2,b.async⟩,
    M.beforeScore k hk j lt d hd v hv,?_,by nofun⟩
  · rw [issueOf,p]
  simp [pipes,Exec.operand?,acc?,p,b.stored,Op.operand?]

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.Store.unique
