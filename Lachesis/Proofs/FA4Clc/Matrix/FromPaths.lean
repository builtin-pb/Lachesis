import Proofs.FA4Clc.Matrix.Transfers
import Proofs.FA4Clc.Matrix.Products
import Proofs.FA4Clc.Matrix.Lanes
import Proofs.FA4Clc.Matrix.Markers
import Proofs.FA4Clc.Routing.Matrix
import Proofs.FA4Clc.Routing.Protocol

/-!
# From lane positions to Tensor Memory accesses

Classify an issued instruction by its position in the actual run.
An enabled multiply must be the warp's elected instruction. Transfers
get their address from the lane and their tile from the path. All
handoffs use the same positions, including the wait before deallocation.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Thread Profile Point)

variable {ℓ : KLaunch} {d : KDecoded} {q : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream} {w : Work ℓ}

private theorem observed : Paths.recorder.keep 1356 ∧
    ∀ pc ∈ [2681,4095,5048], Paths.recorder.keep pc := by native_decide

theorem trace (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d q) (hr : (ℓ.prog d).Runs runs)
    (H : Paths.ProfileOf tape win v f) (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) :
    Trace w f tape := by
  have lt (t : Thread ℓ) : t.2.val < 512 := by
    simpa [KLaunch.nthreads,block,PTX.vol] using t.2.isLt
  have mem {t : Thread ℓ} {n : Nat} (atC : t.1 = w.home) (hit : n < (runs t).length)
      (keep : Paths.recorder.keep (f.pos t n).pc) :
      Paths.listed w t.2 (f.wins t) (f.pos t n) := by
    have eq : Work.ofStream (ℓ := ℓ) t.1 (v t.1) = w := by rw [atC]; exact home.symm
    rw [←eq]
    exact H.entered hit keep
  constructor
  · exact fun _ hn => H.pc hn
  · intro t atC lead
    exact H.earlier home atC ⟨rfl,by simp [Paths.Row.pcs,Paths.Row.extra,lead]⟩
  · intro t n atC _ hit pc
    rw [← H.pc hit] at pc
    exact Table.free hd (lt t) (mem atC hit (by rw [pc]; exact observed.1)) pc
  · intro t p s site
    have label := site.routing
    exact ⟨H.earlier home label.1 (Paths.listed_sync label.2.1),label.instruction hd block checked⟩
  · intro t b o eng
    exact H.earlier home (Fin.ext eng.cta) (multiply_at b o eng.warp (by decide))
  · intro t b j atC half hj
    exact H.earlier home atC (pack_at b half hj _)
  · intro t p m atC mark
    exact ⟨mark.prior hd H home atC,fun h p => mark.seen hd H h p⟩
  · intro t n g z atC hit line on mat
    have active : Table.issued z := mat
    have loc := line
    rw [← H.pc hit] at loc
    obtain ⟨keep,lo⟩ := Table.start hd loc active
    obtain ⟨k,a,b,site⟩ := H.anchor home atC hit keep lo
    rcases Table.position (p := f.pos t n) hd (lt t) site loc active a b with
      ⟨warp,x,o,j,hj,pos⟩|⟨x,move⟩
    · exact ⟨x,.inl ⟨o,j,⟨congrArg Fin.val atC,warp,
        winner hd checked H home atC warp hj hit pos line on⟩,hj,pos⟩⟩
    exact ⟨x,.inr move⟩
  · intro t n b o j eng hj hit pos
    exact multiply hd checked H home eng hj hit pos
  · intro t n b op j _ valid hit pos
    exact lane_seen hd checked H (Table.observed hd block single checked hr) valid hit pos
  · intro t n atC hit bar
    exact Table.sync hd (lt t) (mem atC hit (observed.2 _ bar)) bar

theorem execution (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (checked : Checked d q) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (H : Paths.ProfileOf tape win v f)
    (common : Warp.Common (Mailbox.masks d) tape (fun t => (runs t).length))
    (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home))
    (flow : Routing.Handoffs f (Routing.Site w f) G) : Execution w f tape G := by
  have block := block_of hd hc.admits
  have cover := (Bool.and_eq_true_iff.mp (FA4.of_decode checkedMasks hd)).1
  exact (trace hd block hc.cluster checked hr H home).execution (flow.restrict fun h => h.routing)
    hd block hc.cluster hc.smem checked.ready.supports hr he ha live cover Mailbox.noMask common

#print axioms execution
end Lachesis.FA4Clc.Proof.Matrix
