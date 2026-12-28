import Kernels.FA4Backward.Main.ComputeValuePut
import Kernels.FA4Backward.Main.ComputeValueLife
import Kernels.FA4Backward.Main.LifeTensor

/-! # Ordering and lifetime at every observed tensor cell -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i d r c : Nat}
  {e : H.E} {op : AsyncOp}

theorem Data.pairing (x : Data D H pos c r d e u i op) : ∃ t, Pairing D t c := by
  have rank := x.label.after.2.2.1
  obtain ⟨v,hv,cv,row⟩ := Life.peer (c:=c-c%2) x.active (by omega) (by decide : 384 < 512)
  obtain ⟨t,⟨⟨launch,owner,warpT⟩,el⟩,_⟩ := hv.leader_unique
  have ht : Active D t := ⟨launch.symm.trans hv.launch⟩
  have even : block t%2=0 := by omega
  have role : warp t=12 := by rw [← warpT,warp,row]
  exact ⟨t,⟨ht,even,role,el⟩,owner.symm.trans cv⟩

theorem ordered (path : Load.Evidence D H pos)
    (c r d : Nat) : Ordered H (some 1,.cell c r d) := by
  have full := census (D:=D) (H:=H) (pos:=pos) (fun _ h => path.emb h)
  intro a b va vb pa pb wr ne self
  obtain ⟨_,_,_,x⟩ := full.numerical va pa
  obtain ⟨t,root⟩ := x.pairing
  obtain ⟨i,s⟩ := x.label.item root x
  obtain ⟨j,q⟩ := full.item root vb pb
  exact (encounter path root s q wr).ordered ne self

theorem lifetime (path : Load.Evidence D H pos)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hc : S.prog.Complete H.runs)
    (remote : H.X.Remote e (some 1,.cell c r d)) :
    H.X.InLifetime (H.X.home (some 1,.cell c r d)) e := by
  have full := census (D:=D) (H:=H) (pos:=pos) (fun _ h => path.emb h)
  rw [Life.home_cell]
  rcases full (c:=c) (r:=r) (d:=d) (e:=e) ⟨remote.not_init,remote.1,remote.2.1⟩ with
    g|⟨_,_,_,x⟩|f
  · exact Life.tensor_lifetime (fun _ h => path.emb h) rounds path.runs hc path.proto g.1
  · exact x.lifetime path rounds hc remote
  obtain ⟨t,ht,_,_,cta,_,ev⟩ := f.1
  have origin := Life.origin ht (e:=e) ⟨e,_,_,ev,.inl rfl⟩
  exact (remote.2.2.2 (by rw [Life.home_cell,origin,cta])).elim

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.ordered
#print axioms Lachesis.Backward.Main.Tensor.lifetime
