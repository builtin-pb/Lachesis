import Kernels.FA4SplitContext.SoftOrigin
import Kernels.FA4SplitContext.W15Mb

/-! # Address and scope agreement for the low mbarriers -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {e z : H.E} {x o : Nat} {l : Location}

theorem Initial.fp (h : Initial H x o z) : H.X.fp z = shared x o 8 := by
  obtain ⟨_,_,_,_,ev⟩ := h
  exact W15.shared_fp ev

theorem Initial.first_byte (h : Initial H x o z) :
    H.X.In z (some 1,.byte "__dynamic_shmem__0" (some (x,none)) o) := by
  rw [In,h.fp]
  exact List.mem_map.mpr ⟨0,by simp,rfl⟩

theorem Initial.address (h : Initial H x o z) (same : H.X.SameFp e z)
    (ni : ¬ H.X.IsInit e) : H.X.address e = some 0 := by
  obtain ⟨fp,eq,addr⟩ := fp_raw ni
  have hit := (same _).mpr h.first_byte
  cases fp with
  | nil => simp [In,eq] at hit
  | cons head tail =>
    have mem := (same _).mp (show H.X.In e
        ((ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte head) from by
      rw [In,eq]; exact List.mem_cons_self)
    rw [In,h.fp] at mem
    obtain ⟨j,hj,id⟩ := W15.shared_byte mem
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (o+j)) := inferInstance
    cases (lone.name _).mp id
    rw [addr]
    rfl

theorem Sender.reading (h : Sender H x o e) :
    H.X.Reads e ∧ H.X.Writes e ∧ H.X.fp e = shared x o 8 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,stage⟩|⟨_,_,_,_,_,_,_,_,_,_,ev,_⟩
  · exact ⟨by rw [Exec.Reads,acc?,stage.event]; rfl,by rw [Writes,acc?,stage.event]; rfl,
      W15.shared_fp stage.event⟩
  refine ⟨by rw [Exec.Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,?_⟩
  rw [fp_unit ev]
  simp only [Access.signal,shared,List.map_map]
  rfl

private theorem home (mem : l ∈ shared x o 8) : H.X.home l = (1,x) := by
  obtain ⟨_,_,rfl⟩ := W15.shared_byte mem
  obtain ⟨_,_,_,_,_,_,_,_,locality,_⟩ := H.graph
  rw [locality]
  simp only [Launches.prog,Option.bind_some,H.launches]
  rfl

theorem local_scope (F : Frame H) (ok : slot o)
    (rd : H.X.Reads e) (ob : H.X.obj e)
    (hit : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) o)) :
    H.X.strong e ∧ H.X.proxy e = .generic ∧ H.X.ctaOf e = (1,x) := by
  rcases access F ok.1 ok.small rd.not_init (.inr (.inl ob))
    (x:=x) (List.mem_map.mpr ⟨0,by simp,rfl⟩) hit with
    ⟨t,i,k,pc,op,ht,rfl,corr,st,act⟩ | ⟨_,t,j,i,n,tx,v,kind,ht,same,ev,issuer,_⟩
  · cases act with
    | fresh => rw [Exec.Reads,acc?,st.event] at rd; cases rd
    | arrived | query =>
      exact ⟨by rw [strong,scope?,acc?,st.event]; rfl,
        by rw [proxy,st.event],W15.on_cta st.event ht rfl⟩
  refine ⟨by rw [strong,scope?,acc?,ev]; rfl,by rw [proxy,ev]; rfl,?_⟩
  simp only [ctaOf,thOf,ev,issuer,H.cta_location,ht,same,Access.signal]
  cases hf : (shared x o 8).find? (H.X.space · = .shared) with
  | none => rfl
  | some l => exact home (H:=H) (List.mem_of_find?_eq_some hf)

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.local_scope
