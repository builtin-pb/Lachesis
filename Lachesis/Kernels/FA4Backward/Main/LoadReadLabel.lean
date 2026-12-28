import Kernels.FA4Backward.Main.LoadReadCopies
import Kernels.FA4Backward.Main.LoadReadReport
import Kernels.FA4Backward.Main.LoadReadDirect

/-! # Every labelled traffic event carries the corresponding receipt -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {j m : Nat} {a : Act} {r : Record}

theorem Label.receipt (label : Label D t j a)
    (emb : (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    (lo : (prologue D t).length ≤ j)
    (hr : (H.runs t)[pos t j]? = some r) (form : shape t a m r)
    (atEvent : AtIssue H t (pos t j) e) (obj : H.X.obj e ∨ H.X.blocks e) :
    ∃ c p, p ∈ offsets ∧ Receipt D H pos t j e c p (Arr D H pos) (Wait D H pos) := by
  have later := Receipt.later emb lo
  cases label with
  | @arm z i tick =>
    obtain ⟨u,rfl⟩ := form.1
    refine ⟨block t,z.ready,z.full_or_empty true (by simp),?_⟩
    exact Receipt.signal (u:=u) (k:=(parts z.ready i).sum) (wr:=.release) (sc:=.cta)
      tick.active rfl (.inl ⟨rfl,rfl⟩) later hr atEvent fun ev => ⟨i,0,tick.arm rfl hr ev⟩
  | @lse i tick =>
    obtain ⟨u,rfl⟩ := form.1
    exact ⟨block t,32,by decide,stats_receipt (x:=.log₂) (p:=214016) (u:=u) tick rfl
      later hr atEvent obj⟩
  | @dot i tick =>
    obtain ⟨u,rfl⟩ := form.1
    exact ⟨block t,48,by decide,stats_receipt (x:=.dot) (p:=214528) (u:=u) tick rfl
      later hr atEvent obj⟩
  | @plane i k f h hw elect turn hk =>
    obtain ⟨u,rfl⟩ := form.1
    exact ⟨block t,f.barrier,by cases f <;> decide,
      plane_receipt (u:=u) f h hw elect turn hk rfl later hr atEvent obj⟩
  | @release z i tick stat =>
    obtain ⟨u,rfl⟩ := form.1
    refine ⟨block t,z.ready+8,z.full_or_empty false (fun kt => Bool.noConfusion (tick.kt kt).1),?_⟩
    exact Receipt.signal (u:=u) (k:=0) (wr:=.release) (sc:=.cta)
      tick.active rfl (.inl ⟨rfl,rfl⟩) later hr atEvent fun ev =>
        ⟨i,warp t-4,tick.release stat rfl hr ev⟩
  | @report z i ticks tile =>
    obtain ⟨u,rfl⟩ := form.1
    obtain ⟨c,good⟩ := report_receipt ticks tile emb hr atEvent obj
    exact ⟨c,z.ready+8,z.full_or_empty false
      (fun kt => Bool.noConfusion ((ticks 0 (by decide)).kt kt).1),good⟩
  | @vote z i tick peer =>
    obtain ⟨u,rfl⟩ := form.1
    refine ⟨block t-block t%2,z.ready,z.full_or_empty true (by simp),?_⟩
    refine Receipt.signal (u:=u) (k:=0) (wr:=.relaxed) (sc:=.cluster)
      tick.active (by omega) (.inr rfl) later hr atEvent ?_
    exact fun ev => ⟨i,1,tick.vote peer rfl hr ev⟩
  | @probe z i h hw ok =>
    obtain ⟨u,rfl⟩ := form.1
    refine ⟨block t,z.ready,z.full_or_empty true (by simp),?_⟩
    refine Receipt.poll (u:=u) (sc:=.cluster) (odd:=(i%2 == 0)) (rd:=.acquire)
      h (.inr rfl) later hr atEvent ?_
    exact fun ev => ⟨i,.inr ⟨t,z,u.own 1,h,hw,ok,rfl,ev⟩⟩
  | @poll z b i h hw ok =>
    obtain ⟨u,rfl⟩ := form.1
    refine ⟨block t,z.offset (!b),z.full_or_empty _ (fun kt => by rw [(ok.2 kt).1]; rfl),?_⟩
    refine Receipt.poll (u:=u) (sc:=z.testScope b t) (rd:=.acquire) (odd:=(Feed.phase b i%2 == 0))
      h (by unfold Feed.testScope Feed.scope; split_ifs <;> simp) later hr atEvent ?_
    exact fun ev => ⟨Feed.phase b i,.inl ⟨t,z,b,i,u.own 1,h,hw,ok,rfl,rfl,ev⟩⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Label.receipt
