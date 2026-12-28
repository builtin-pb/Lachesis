import Kernels.FA4SplitContext.InputUnitGlobal
import Kernels.FA4SplitContext.InputUnitShared

/-! # Nonwriting unit accesses in shared memory are matrix reads
The loader reads only heap locations. The remaining issue is local
to the accessed CTA and lies in the elected matrix warp. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec Corr.Fix
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x j : Nat}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (ht : t.1.val=1) {r z : H.E} {b : Access Location H.E .unit}
include F D G R U ht

theorem mma (ev : H.X.ev r = .unit z b) (who : H.X.thOf r = some t)
    (hit : H.X.In r (Output.atByte x j)) (nw : ¬H.X.Writes r) :
    t.2.2.val/32=12 ∧ x=t.2.1.val ∧
      ∃ i d dims ws, H.X.ev z=.own t (t,i) 0 (.issue (.mma d dims ws)) := by
  obtain ⟨i,y,w,mark,hr,ne⟩ := Async.issued ev who
  obtain ⟨a',s,z',pc,kn,run,next⟩ := inspect F ht mark hr (fun q => ne q.1)
  rcases (Async.shared_test H ht).route ht pc kn run next with loader|other
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp loader
    have hw := (atDispatch ht run pc kn).2 (Nat.ble_eq.mp lo) (Nat.blt_eq.mp hi)
    have src := (Async.loader_source F D G R U ht ev who nw hw).1
    rcases src.byte ht ev hit with ⟨_,_,_,_,_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq
  obtain ⟨⟨k,own⟩,us,hu,q,hq,fp,wr⟩ := Async.raw ev mark hr
  rw [In,fp_unit ev,fp] at hit
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  have non : q.op.writes=false := by rw [←wr]; simpa [Writes,acc?,ev] using nw
  obtain ⟨same,reg,d,dims,ws,st,get,all⟩ := other us hu q hq non x j (lone.mem.mp hit)
  rw [get,Option.bind_some] at own
  obtain rfl := all y (List.mem_of_getElem? own)
  have start : body a'.pc := by rw [pc];rfl
  have small := Matrix.Gate.limit (syncAlong ht (syncSeed pc kn) start run).2 H ht next
  have allow := Overlay.onPath ht start (Visit.seed pc kn) (by rw [pc]; rfl) run small
  rw [reg] at allow
  exact ⟨Nat.beq_eq.mp allow,same,i,d,dims,ws,mark⟩

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.mma
