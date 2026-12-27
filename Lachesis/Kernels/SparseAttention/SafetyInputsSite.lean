import Kernels.SparseAttention.MemoryInputCover
import Kernels.SparseAttention.MemorySpanRank
import Kernels.SparseAttention.MmaProfileInputs
import Kernels.SparseAttention.MemoryTraffic

/-! # Recover the actual issue underlying a shared input byte -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j r p I b m n z c g : Nat} {e x : H.E} {S : Cursor} {op : AsyncOp}

theorem actualIssue (clock : Bank.Clock H) (hz : z < 204800)
    (head : H.X.ev x = .own t (t,n) 0 (.issue op))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z)) :
    ∃ R T tick, Actual H e t n R T tick := by
  cases he : H.X.ev e with
  | init | own => simp [Exec.issueOf,he] at iss
  | unit y a =>
    have acc : (⟨.unit,a.op⟩ : Sigma (Op H.E)) ∈ H.X.acc? e := by rw [Exec.acc?,he];rfl
    obtain ⟨ni,mem⟩ := Exec.acc_mem acc
    obtain ⟨u,l,R,T,tick,h⟩ := actualShared clock
      (fun safe => by have := safe _ _ rfl;omega) mem hit ni
    rw [Exec.issueOf,he] at iss
    cases iss
    cases h.occurs with
    | own h' _ => cases h'.symm.trans he
    | unit h' hy _ _ =>
      cases h'.symm.trans he
      cases hy.symm.trans head
      exact ⟨R,T,tick,h⟩

def Marked (S : Cursor) (seen : Bool) :=
  S.stores = 0 ∧ S.seen = seen ∧ ∃ a, S.mark = some a ∧ Bank.Cell a.offset

theorem Marked.eq {T : Cursor} {seen : Bool} (s : Marked S seen) (u : Marked T seen)
    (clock : Bank.Clock H) (idx : AtIssue H t n S) (prior : Prior H t n T) : S = T := by
  obtain ⟨a,h,span⟩ := idx
  obtain ⟨st,v,q,hq,cq⟩ := s
  obtain rfl := Option.some.inj (hq.symm.trans h)
  obtain ⟨st',v',_,hm,cm⟩ := u
  obtain ⟨rfl,count⟩ := span.recover clock prior cq hm cm
  cases S; cases T
  rw [Cursor.mk.injEq]
  exact ⟨h.trans hm.symm,count.symm,st.trans st'.symm,v.trans v'.symm⟩

private theorem blockMark {o : Nat} (h : Bank.Cell o) :
    Marked (block o p i) true := ⟨rfl,rfl,_,rfl,h⟩

theorem Kind.marked (h : Kind k r p I z b m S op) : Marked S true := by
  cases h with
  | copy => unfold queryPos; split <;> exact blockMark (by unfold Bank.Cell;decide)
  | key =>
    unfold scorePos
    split
    · exact blockMark (by unfold Bank.Cell;decide)
    · exact blockMark (by unfold Bank.Cell;omega)
  | value => exact blockMark (by unfold Bank.Cell;decide)

private theorem seen {T : Cursor} {R : Rec} {tick : Option MbOp}
    (body : Actual H e t n R T tick) (hw : wp t = 8)
    (head : H.X.ev x = .own t (t,n) 0 (.issue op))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z))
    (hop : op.committed = true) : Marked T true := by
  rcases body.site with ⟨_,_,_,_,_,_,site⟩|⟨_,hi,_⟩|⟨lo,_⟩|⟨lo,_⟩
  · cases site with
    | commit cell => exact blockMark cell
    | load _ ev =>
      have at_ := body.occurs
      have hr := body.recd
      obtain ⟨_,_,_,_,rfl⟩ := ev
      obtain ⟨_,_,mem⟩ := at_.member hr hit (by rw [iss];nofun)
      obtain ⟨_,ho,eq⟩ := (mem.fromIssue rfl).head
      cases eq.symm.trans iss
      cases ho.symm.trans head
      cases hop
    | copy => split <;> exact blockMark (by unfold Bank.Cell;decide)
    | rotary | product => exact blockMark (by unfold Bank.Cell;decide)
    | main => exact blockMark (by unfold Bank.Cell; omega)
  all_goals omega

theorem sample {v : Val} {ls : List Loc} (clock : Bank.Clock H)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) (hw : Issuer t)
    (hz : z < 204800) (idx : AtIssue H t n S)
    (head : H.X.ev x = .own t (t,n) 0 (.issue op))
    (rd : H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩)
    (loc : LocalBytes t.1 ls) (hit : sm t.1 z ∈ ls)
    (site : Kind k r p I z b m S op) : Use H t.1 z e b := by
  have iss : H.X.issueOf e = some x := by rw [Exec.issueOf,rd]
  have ha : H.X.In e (sm t.1 z) := by rw [Exec.In,Exec.fp,rd]; exact hit
  obtain ⟨_,_,_,body⟩ := actualIssue clock hz head iss ha
  obtain rfl := site.marked.eq (seen body hw.1 head iss ha site.committed) clock idx body.prior
  exact .sample ⟨⟨rfl,vis,ha⟩,hw,site,body.prior,body.enter,x,ls,v,head,rd,loc⟩

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.sample
