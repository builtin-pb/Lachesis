import Kernels.FA4Backward.Main.ForwardSlice
import Kernels.FA4Backward.Main.ForwardClearCompute
import Kernels.FA4Backward.Main.ComputeValuePosters

/-! # Credit by each of the eight compute warps per CTA -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Compute

theorem Clock.returnP (ctx : Clock σ D pos (8*i+3)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (el : lane t = leader D t) :
    ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block t)) 72) i (Pulse.rankSeat t) a := by
  refine ctx.credit (Pulse.readyP h hw hi el) rfl (Pulse.credit (Pulse.rank_lt hw))
    (post_pair hw hi el 0) ?_
  apply (ctx.stat (b:=true) h hw hi.le).less
  change (statBook D t).baseAt i + Pulse.send D t 72 i (Pulse.rankSeat t) + 1 ≤ _
  rw [edgeAt,statEnd,ite_eq_right hi.ne,ite_eq_left rfl]
  simp only [Pulse.send,probabilities,notify,signalPair,picked,gate,el,
    ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
  omega

theorem Clock.returnDS (ctx : Clock σ D pos (8*i+6)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (el : lane t = leader D t) :
    ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block t)) 88) i (Pulse.rankSeat t) a := by
  refine ctx.credit (Pulse.readyDS h hw hi el) rfl (Pulse.credit (Pulse.rank_lt hw))
    (post_pair hw hi el 1) ?_
  apply (ctx.stat (b:=false) h hw hi.le).less
  change (statBook D t).baseAt i + Pulse.send D t 88 i (Pulse.rankSeat t) + 1 ≤ _
  rw [edgeAt,statEnd,ite_eq_right hi.ne,ite_eq_right (by decide)]
  simp only [Pulse.send,Compute.iteration,Compute.returned,signalPair,picked,gate,el,
    ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
  omega

theorem ds_credit (hi : i < work D t) (el : lane t = leader D t) :
     (statEnd D true (i+1) t)[Pulse.send D t 96 i (Pulse.rankSeat t)]? =
      some (.signal (sharedBytes (Pulse.base (block t)) 96 8) .cluster .relaxed 0) := by
    rcases (show i+1 ≤ work D t from hi).lt_or_eq with mid|last
    · simp only [statEnd,Pulse.send,mid,ite_eq_right mid.ne,↓reduceIte,
        probabilities,a1723,a1735,a1769,prior,picked,gate,el,Nat.succ_ne_zero]
      rfl
    simp only [statEnd,Pulse.send,ite_eq_right (not_lt.mpr last.ge),
      ite_eq_left last,Final.release,picked,gate,el,↓reduceIte]
    rfl

theorem Clock.releaseDS (ctx : Clock σ D pos (8*(i+1)+3)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (el : lane t = leader D t) :
    ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block t)) 96) i (Pulse.rankSeat t) a := by
  have hit := ds_credit hi el
  obtain ⟨atJ,pay⟩ := slice (stat_path D ⟨hw,hi⟩ true) (ctx.stat (b:=true) h hw hi) hit
    (n:=Pulse.sendAt D t 96 i (Pulse.rankSeat t)) rfl
  exact ctx.credit (Pulse.staged h hw hi el) rfl (Pulse.credit (Pulse.rank_lt hw)) atJ pay

theorem Clock.ranked (h : Active D t) (even : block t%2 = 0) (hi : i < work D t)
    (paid : ∀ ⦃u⦄, Active D u → 4 ≤ warp u ∧ warp u < 12 → i < work D u →
      lane u = leader D u →
      ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block u)) p) i (Pulse.rankSeat u) a)
    (size : (Word.mode (.mb (block t) p) i).slots = 16) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) i := by
  intro k hk
  rw [size] at hk
  have same : Pulse.base (block t+k/8) = Pulse.base (block t) := by unfold Pulse.base; omega
  obtain ⟨u,hu,c,w,el,eq⟩ := chosen_at h same (show 4+k%8 < 16 by omega)
  have all := paid hu ⟨by omega,by omega⟩ (hi.trans_eq eq.symm) el
  rw [show Pulse.rankSeat u = k by unfold Pulse.rankSeat; omega,c,same,
    show Pulse.base (block t) = block t by unfold Pulse.base; omega] at all
  exact all

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.releaseDS
