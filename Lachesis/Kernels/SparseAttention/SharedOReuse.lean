import Kernels.SparseAttention.SharedODrain
import Kernels.SparseAttention.SharedOTime

/-! # Acquiring the previous PV and returning the buffer to gather -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

theorem Station.acquire (clock : Bank.Clock H) (at_ : Station H c t i B p) :
    ∃ j wait v n f, H.AtTick t j (pvMark B) ∧
      H.X.ev wait = .own t (t,j) 1 (CLC.waited t.1 (229464+8*(B%3)) (B/3+1) v) ∧
      H.X.BasePath wait f ∧ H.X.ev f = .own t (t,n) 0 (.fence (.proxy (.sp .shared))) ∧ n < i := by
  obtain ⟨n,f,ni,hf,_,span⟩ := at_.openAt
  obtain ⟨_,pr,mark⟩ := at_.fromPV
  obtain ⟨j,ji,hj,_⟩ := pr _ mark
  have jn : j < n := by
    by_contra! ge
    obtain ⟨r,hr,tag,_⟩ := clock.tag hj
    apply span _ ge ji
    cases tag with
    | wait => exact ⟨_,hr,_,_,_,_,rfl⟩
  obtain ⟨wait,v,hw⟩ := wait_of clock hj hf jn
  exact ⟨j,wait,v,n,f,hj,hw,Input.waited hw hf (by rw [tcgen05,hf]) jn,hf,ni⟩

theorem Write.outgoing (clock : Bank.Clock H) (site : Write H c z e B t i p a v)
    (hit : H.X.In e (sm c z)) : Outgoing H c z e B true := by
  obtain ⟨w,I,vis,end_⟩ := site.visit
  obtain ⟨fp,r,ev⟩ := site.event
  have wr : H.X.Writes e := by rw [Writes,ev,acc?,ev];rfl
  refine ⟨⟨.inr wr,hit,by simp [IsInit,ev]⟩,.write site.cta ev,⟨fun _ => rfl,fun _ => wr⟩,
    fun _ => by rw [proxy,ev],site.byte.bounds.1,.write site,
    t,w,p,I,site.cta,site.soft,vis,end_,?_,?_⟩
  · obtain ⟨j,wait,u,n,f,tick,hw,path,hf,ni⟩ := site.acquire clock
    refine ⟨j,wait,u,tick,hw,?_⟩
    intro x hx shared ne past
    rw [← site.cta] at shared
    exact sharedOverwrite shared hx ne hf ev (past.path path) ni
  · intro j x val tick posted y hy shared ne path
    obtain ⟨R,hr,_,_,one,_⟩ := site.record
    have ij : i < j := by
      refine lt_of_le_of_ne (site.until clock tick) ?_
      rintro rfl
      obtain rfl := CLC.one_own ev posted hr ⟨_,one⟩
      cases ev.symm.trans posted
    obtain ⟨n,f,before,after,hf⟩ :=
      site.afterProxy posted ij (reset clock site.soft tick).1
    have wf := (CausalPo.ordinary (H.po ev hf (.inl before)) (by rw [tcgen05,ev])
      (by rw [tcgen05,hf])).base
    have fx := (CausalPo.ordinary (H.po hf posted (.inl after)) (by rw [tcgen05,hf])
      (by rw [tcgen05,posted];rfl)).base
    exact .inl (.cross ne wf.reach (.inl (by rw [proxy,ev]))
      (.inr (shared.fence hy site.cta hf)) (fx.trans path))

theorem Read.outgoing (clock : Bank.Clock H) (site : Read H c z e B t i p a)
    (hit : H.X.In e (sm c z)) : Outgoing H c z e B false := by
  obtain ⟨w,I,vis,end_⟩ := site.visit
  obtain ⟨issue,fp,r,head,ev,_⟩ := site.event
  obtain ⟨_,_,byte⟩ := site.byte
  have rd : H.X.Reads e := by rw [Reads,acc?,ev];rfl
  refine ⟨⟨.inl rd,hit,rd.not_init⟩,.read site.cta head ev,
    by simp [Writes,acc?,ev,Op.writes],nofun,byte.bounds.1,.read site,
    t,w,p,I,site.cta,site.soft,vis,end_,?_,?_⟩
  · obtain ⟨j,wait,u,n,f,tick,hw,path,hf,ni⟩ := site.acquire clock
    refine ⟨j,wait,u,tick,hw,?_⟩
    intro x hx shared ne past
    have wf := Input.waited hw head (by rw [tcgen05,head];rfl) (by
      obtain ⟨_,prior,mark⟩ := site.fromPV
      obtain ⟨_,lt,prev,_⟩ := prior _ mark
      exact (clock.at_unique prev tick (lastCell B)) ▸ lt)
    have unit : H.X.BasePath issue e :=
      IssueEdge.base ⟨by rw [obj,acc?,ev];rfl,by rw [issueOf,ev]⟩
    exact shared.same site.shared hx hit ne (past.path (wf.trans unit))
  · intro j x val tick posted y hy shared ne path
    obtain ⟨R,hr,one⟩ := site.record
    have ij : i < j := by
      refine lt_of_le_of_ne (site.until clock tick) ?_
      rintro rfl
      obtain rfl := CLC.one_own head posted hr ⟨_,one⟩
      cases head.symm.trans posted
    have done := site.complete ij posted (by rw [tcgen05,posted];rfl)
      (reset clock site.soft tick).2
    exact site.shared.same shared hit hy ne (done.path path)

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Read.outgoing
