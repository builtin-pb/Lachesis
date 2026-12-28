import Kernels.FA4Backward.Main.LoadReadNotify
import Kernels.FA4Backward.Main.LoadReadHeard
import Kernels.FA4Backward.Main.ComputeValueResponse
import Kernels.FA4Backward.Main.PulseTagged

/-! # The local CTA release before recycling K and V storage

At the end of the loader's own final interval its elected lane
publishes both preceding full acquires to every epilogue lane. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 820000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k s : Nat} {x y : H.E}
  {a : Tile.Plane} {d : Grad}

theorem wake_at (h : Active D t) (hw : warp t = 13) (el : lane t = leader D t) :
    (Main.actions D t)[Pulse.sendAt D t 328 0 0]? = some (witness t) := by
  change (Main.actions D t)[(loadBook D t).baseAt (work D t) +
    ((drain D t (work D t-1)).length - 6)]? = _
  apply (load_exact D hw).get
  · change work D t < work D t-1+2
    omega
  have terminal : (loadBook D t).turn (work D t) = drain D t (work D t-1) := by
    have eq : work D t-1+1 = work D t := by have := h.tiles.1; omega
    calc
      _ = (loadBook D t).turn (work D t-1+1) := congrArg (loadBook D t).turn eq.symm
      _ = _ := by simp only [loadBook,Book.sandwich,lt_self_iff_false,↓reduceIte]
  rw [terminal]
  simp only [drain,wake,waits,tensor,expect,picked,gate,el,↓reduceIte] <;> rfl

theorem probes_first {z : Feed} (el : lane t = leader D t) (pair : z = .q ∨ z = .g) :
    z.probeAt D t (work D t) < Pulse.sendAt D t 328 0 0 := by
  rcases pair with rfl|rfl <;>
    simp only [Pulse.sendAt,Pulse.send,show (328:Nat) ≠ 296 by decide,Feed.probeAt,Feed.pageStart,Feed.sectionNo,Feed.book,
      Feed.probeSlot,Feed.pickWidth,drain,wake,waits,tensor,expect,picked,gate,el,↓reduceIte,
      reduceCtorEq,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem Spill.woke (w : Spill D H pos u d s k y) (fill : Writer D H pos t a i j x)
    (path : Evidence D H pos) (same : block t = block u) :
    ∃ e q v z, H.X.ev e = .own t (t,pos t (Pulse.sendAt D t 328 0 0)) 0
        (.acc ⟨sharedBytes (block t) 328 8,.rmw (.strong (.relaxed,.release) .cta)
          (.mb 1 0) (some .ret) v⟩) ∧
      H.X.ev q = .own u (u,pos u (Final.waitAt D u .v+2)) 1
        (.acc ⟨sharedBytes (block u) 328 8,
          .read (.strong .acquire .cluster) (.wait (.parity false)) z⟩) ∧
      H.X.BasePath e q := by
  obtain ⟨q,z,wait,ask⟩ := Tensor.acquired path w.active w.past
    (by decide : 328 ∈ Pulse.offsets) (Final.loader_at D w.role) (by have := w.past_proxy; omega)
  rw [← same] at ask
  obtain ⟨e,v,ev,heard⟩ := Tensor.voted path (Pulse.wake_ticket fill.active fill.role fill.chosen)
    rfl (sc:=.cta) (wr:=.release) (wake_at fill.active fill.role fill.chosen) ask
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  have ms : H.X.MorallyStrong e q := by
    classical
    refine MorallyStrong.of_strong ?_ ?_ ?_ ?_ ?_ ?_
    · simp [strong,scope?,acc?,ev,Op.scope?]
    · simp [strong,scope?,acc?,wait,Op.scope?]
    · rw [ctaOf_own ev,ctaOf_own wait,ct]
      exact Prod.ext (fill.active.launch.trans w.active.launch.symm) same
    · rw [proxy_own ev,proxy_own wait]
    · rw [← same] at wait
      exact (fp_own ev).trans (fp_own wait).symm
    rw [← same] at wait
    exact (Exec.address_own ev).trans (Exec.address_own wait).symm
  exact ⟨e,q,v,z,ev,wait,((heard ms).2 (by simp [rel,acc?,ev,Op.rel])
    (by simp [acq,acc?,wait,Op.acq,pollOrder])).base
      (not_restrictedFence_acc ev) (not_restrictedFence_acc wait)⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Spill.woke
