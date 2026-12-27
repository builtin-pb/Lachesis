import Kernels.SparseAttention.SharedOTag
import Kernels.SparseAttention.SharedOBridge
import Kernels.SparseAttention.MemoryProxy

/-! # Every group read is reported after its commit -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

theorem Read.complete {stage : Nat} {act : Access Loc Empty .thread}
    (site : Read H c z e B t i p a) (lt : i < j)
    (later : H.X.ev y = .own t (t,j) stage (.acc act))
    (plain : H.X.tcgen05 y = false) (drained : Sent (H.runs t) j .drained) :
    H.X.BaseCause e y := by
  obtain ⟨l,ll,lj,⟨_,hl,com⟩,out⟩ := drained nofun i lt site.record
  obtain ⟨m,lm,mj,_,hm,done⟩ := out rfl
  unfold Commit at com
  unfold Drain at done
  obtain ⟨w,hw⟩ := H.earlier later (.inl lj) (n := 0) (j := 0)
    (z := .commitGroup true) (by rw [own_at hl,com]; rfl)
  obtain ⟨b,hb⟩ := H.earlier later (.inl mj) (n := 0) (j := 0)
    (z := .asyncWait (.groupRead 0)) (by rw [own_at hm,done]; rfl)
  obtain ⟨issue,_,_,head,read,_⟩ := site.event
  have reported : H.X.CompletedBy e b := by
    refine ⟨by rw [obj,acc?,read]; rfl,
      .inr ⟨issue,.bulkGroup,⟨by rw [issueOf,read],by rw [asyncOp,head]⟩,?_⟩⟩
    rw [TrackedByArm,hb]
    refine ⟨.inl rfl,⟨w,H.po head hw (.inl ll),⟨_,_,_,hw⟩,H.po hw hb (.inl lm)⟩,?_⟩
    rw [operand?,acc?,read];rfl
  exact reported.reach.path (CausalPo.ordinary (H.po hb later (.inl mj))
    (by rw [tcgen05,hb]) plain).base

theorem Read.shared (site : Read H c z e B t i p a) : Shared H c e := by
  obtain ⟨_,_,_,head,read,loc⟩ := site.event
  refine ⟨?_,?_⟩
  · refine proxy_async (c := .bulkGroup) read rfl (by rw [asyncOp,head]) rfl ?_
    intro l hl
    obtain ⟨_,rfl⟩ := loc _ hl
    rw [H.graph.space]
    nofun
  · intro l hl
    rw [In,Exec.fp,read] at hl
    rw [← site.cta]
    exact loc _ hl

theorem Write.afterProxy (site : Write H c z e B t i p a v) {stage : Nat}
    {act : Access Loc Empty .thread} (later : H.X.ev y = .own t (t,j) stage (.acc act))
    (lt : i < j) (closed : Closed (H.runs t) j) :
    ∃ l f, i < l ∧ l < j ∧ H.X.ev f = .own t (t,l) 0 (.fence (.proxy (.sp .shared))) := by
  obtain ⟨l,il,lj,f⟩ := closed i lt site.record
  obtain ⟨e,he⟩ := proxyAt later lj f
  exact ⟨_,_,il,lj,he⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Read.complete
