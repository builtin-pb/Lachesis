import Kernels.SparseAttention.OutputFence
import Kernels.SparseAttention.OutputPublication
import Kernels.SparseAttention.NamedCross

/-! # The actual path publishing each shared output vector

The named barrier turn is independent of the optional Tensor Memory
load and election. A generic store reaches the proxy fence and the
matching turn carries it to the elected sender's bulk issue. -/

namespace Lachesis.SparseAttention.Output
open Front Exec Box

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
    {r s j i p I h v mo no a b m n x y : Nat} {F : Soft.Family k H.runs t.1 r I}
    {xs ys : List Tree.Item} {f g acc acc' vs vs' : Nat → Nat}
    {l l' : Bool} {issue rd wr : H.E} {fp src : List Loc} {val : Val}
    {c : Fin k.nctas}

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option pp.maxSteps 170

private theorem share (exe : (k.prog d).Executes H.runs H.X)
    (hc : t.1 = u.1) (hu : wp u < 2) (elect : elected u)
    (send : Batch t r s j a m mo l xs acc vs) (recv : Batch u r s j b n no l' ys acc' vs')
    (pt : Tree.Positions (H.runs t) xs f) (pu : Tree.Positions (H.runs u) ys g)
    (ct : Named.Clock H t (m+loads l) x y) (cu : Named.Clock H u (n+loads l') x y)
    (hv : v < 8)
    (write : H.X.ev wr = .own t (t,f (mo+loads l+v)) 0 (.acc ⟨fp,.write .weak i⟩))
    (head : H.X.ev issue = .own u (u,g (no+loads l'+11+extra j)) 0 (.issue .bulkGroup))
    (read : H.X.ev rd = .unit issue ⟨src,.read .weak (.feed .src) val⟩) :
    H.X.Cause wr rd := by
  have matched := ct.cross cu hc pt pu send.sync recv.sync (.inl rfl)
  obtain ⟨_,arrive,_⟩ := send.sync.barrier pt
  obtain ⟨_,_,wait⟩ := recv.sync.barrier pu
  obtain ⟨arr,ea⟩ := exe.own_event arrive
  obtain ⟨ack,eb⟩ := exe.own_event wait
  have sync := matched arr ack _ _ _ ea eb
  have barrier := sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc eb)
  obtain ⟨x,_,atF,obs,_⟩ := send.proxy.record pt
  have here : ownAt H.runs t (f (mo+loads l+8)) 0 0 =
      some (.fence (.proxy (.sp .shared))) := by
    rw [own_at atF,obs.effect]
    rfl
  obtain ⟨fence,ef⟩ := exe.own_event here
  have path₁ := CausalPo.ordinary (H.po ef ea (.inl (pt.mono (by omega))))
    (by rw [tcgen05,ef]) (by rw [tcgen05,ea])
  have path₂ := CausalPo.ordinary (H.po eb head (.inl (pu.mono (by omega))))
    (by rw [tcgen05,eb]) (by rw [tcgen05,head]; rfl)
  refine History.source_cause hc write ef head read ?_ (pt.mono (by omega))
    ((path₁.base.trans barrier).trans path₂.base)
  obtain ⟨x,_,atIssue,obs,_⟩ := (recv.send hu elect).record pu
  rw [obs.effect] at atIssue
  obtain ⟨iss,z,cp,_,ez,ew,only,work⟩ := exe.store_events atIssue
  obtain rfl := only _ _ head
  rcases work _ _ read with rfl | rfl
  · rw [ez] at read
    cases read
    intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,rfl⟩
  · rw [ew] at read
    cases read

theorem published {F : Soft.Family k H.runs c r I}
    (exe : (k.prog d).Executes H.runs H.X) (clock : F.Timed H p) :
    Transfers F H.X H.X.Cause := by
  intro h hh elect j hj issue rd a src t head read l hl v hv wr fp i lane write
  have wt : wp (F.thread 0 h) < 2 := by rw [F.warp (by decide) hh]; omega
  have tv := F.valid _ wt _ hl
  have uv := F.valid 0 (by decide) _ hh
  have tclock := ((clock _ wt _ hl).terminal tv).stats tv
  have uclock := ((clock 0 (by decide) _ hh).terminal uv).stats uv
  have sb := tv.outSites.batches j hj
  have rb := uv.outSites.batches j hj
  have ct := (tclock.batchAt tv hj.le).loaded tv.output sb
  have cu := (uclock.batchAt uv hj.le).loaded uv.output rb
  exact share exe ((F.block _ wt _ hl).trans (F.block 0 (by decide) _ hh).symm)
    wt elect sb rb tv.output uv.output ct cu hv write head read

theorem delivery {F : Soft.Family k H.runs c r I}
    (exe : (k.prog d).Executes H.runs H.X) (clock : F.Timed H p)
    (last : Transfers F H.X (Last H.X)) : Delivery F H.X := by
  intro h hh elect j hj issue rd a src t head read l hl v hv wr fp i lane write
  exact ⟨published exe clock _ hh elect _ hj _ _ _ _ head read _ hl _ hv _ _ _ write,
    last _ hh elect _ hj _ _ _ _ head read _ hl _ hv _ _ _ write⟩

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.published
