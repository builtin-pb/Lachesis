import Kernels.FA4SplitContext.MatrixProgressCreditArrival
import Kernels.FA4SplitContext.MatrixProgressWait

/-! # The release word for the epilogue -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix.Overlay Classical

theorem Bank.word (A : Bank σ t B)
    (used : ∃ e, σ.H.X.fp e=shared t.2.1.val 256 8 ∧ σ.H.X.Reads e ∧ σ.H.X.obj e) :
    ∃ z, σ.H.X.MbWord (traffic σ.H t.2.1.val 256) z ⟨4,by decide⟩ ∧
      σ.H.X.fp z=shared t.2.1.val 256 8 := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  obtain ⟨r,fp,rd,ob⟩ := used
  have ok : Low.slot 256 := by unfold Low.slot; decide
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) 256) ∈
      shared t.2.1.val 256 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,z,fresh,_⟩ := Low.read σ.frame (barriers σ.frame) ok rd (.inl ob) mem (by rwa [In,fp])
  refine ⟨z,⟨object σ.frame D G R ok fresh,?_⟩,fresh.fp⟩
  intro e he
  obtain ⟨rd,wr,eq⟩ := (traffic_iff.mp he).reading
  obtain ⟨u,i,hu,hx,arr,role⟩ := Credit.origins σ.frame le_rfl (by decide) (traffic_iff.mp he)
  have warp := (role.resolve_right (by rintro ⟨eq,_⟩;cases eq)).2
  obtain ⟨_,P,checked⟩ := A.corr.active hu warp B (A.owner.trans hx.symm)
  obtain ⟨_,_,_,st⟩ := arr.point warp checked
  exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,eq,fresh.fp],
    by rw [wv,rv,acc?,st.event];rfl⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
