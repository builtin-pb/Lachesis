import Kernels.FA4Backward.Main.ComputeValuePages

/-! # Issuing lane in a prefix

An ordinal is determined by the elected lane and the launch, even
before the warp has completed its script. This is the portion of
ComputeValuePages and ComputeValuePost that uses no final path. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load Chunks Main.Bundle Pulse

set_option maxHeartbeats 380000
set_option maxRecDepth 14200

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {pos : Nat → Nat}
    {i j k p r : Nat}

structure Selected (D : Setup S) (t : S.Thread) : Prop where
  active : Active D t
  even : block t%2 = 0
  role : warp t = 12
  elect : lane t = leader D t

theorem Elected.selected (h : Elected D H t pos) : Selected D t :=
  ⟨h.active,h.even,h.role,h.elect⟩

private theorem Selected.completion (h : Selected D t)
    (eq : sendAt D t p i 0 = (mmaBook D t).baseAt j+r)
    (hj : j ≤ work D t)
    (lt : site D t k < (mmaBook D t).baseAt j+r)
    (atR : ((mmaBook D t).turn j)[r]? = some (.commitBoth t p)) :
    Completion D t k p i := by
  unfold Completion
  rw [eq]
  exact ⟨lt,(mma_exact D h.role h.even).get (show j < work D t-1+2 by omega) atR⟩

theorem Selected.key_end (h : Selected D t) :
    Completion D t (dkAt D t (work D t-1) 7) 120 0 := by
  have pos := h.active.tiles.1
  refine h.completion (j:=work D t) (r:=20) ?_ le_rfl ?_ ?_
  · change (mmaBook D t).baseAt (work D t) + Pulse.send D t 120 0 0 = _
    simp [Pulse.send,aK,Chunks.kv,eight,report,picked,gate,h.elect]
  · have siteLast := page_site h.elect (show work D t - 1 < work D t by omega)
    rw [Nat.sub_add_cancel pos] at siteLast
    rw [siteLast]
    simp only [dkAt,more,site,↓reduceIte]
    omega
  rw [drain_at_work pos]
  simp only [a1446,aK,Chunks.kv,eight,report,picked,gate,h.elect,↓reduceIte]
  rfl

theorem Selected.value_end (h : Selected D t) :
    Completion D t (dvAt (work D t-1) 7) 112 0 := by
  have pos := h.active.tiles.1
  refine h.completion (j:=work D t) (r:=1) rfl le_rfl ?_ ?_
  · have siteLast := page_site h.elect (show work D t - 1 < work D t by omega)
    rw [Nat.sub_add_cancel pos] at siteLast
    rw [siteLast]
    unfold dvAt site
    split <;> omega
  rw [drain_at_work pos]
  simp only [a1446,report,picked,gate,h.elect,↓reduceIte]
  rfl

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Selected.value_end
