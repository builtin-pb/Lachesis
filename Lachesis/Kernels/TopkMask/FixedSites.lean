import Kernels.TopkMask.BeforeDigits
import Kernels.TopkMask.ResetTape
import Kernels.TopkMask.LaneSite

/-! # The barriers in the handoff, setup and reset

Each shape names every possible meeting even if an earlier one failed.
A block that leaves without clearing uses only the first two reset sites.
-/

namespace Lachesis.TopkMask
open Front Lane

variable {S : Launches} {t : S.Thread} {f : Nat → Nat} {i phase k m : Nat} {xs : Actions}

theorem Signal.tagged {a b n : Nat} {x y z : Val} :
    Tagged t f (Signal.actions t a b n x y z) := by
  unfold Signal.actions
  split
  · exact Quiet.fence.cons (Quiet.add.cons Quiet.waiting.tagged)
  · exact Tagged.nil

theorem Copy.Handoff.tagged (h : Copy.Handoff t i phase m xs)
    (first : f m = Site.copyWait) (last : f (m+1) = Site.copyClear) : Tagged t f xs := by
  obtain ⟨a,x,y,b,c,rfl⟩ := h
  apply Tagged.append
  · apply Tagged.append
    · apply Tagged.append
      · exact Signal.tagged
      · exact Tagged.bar (pc := Site.copyWait) rfl first
    · exact Tagged.bar (pc := Site.copyClear) rfl last
  unfold Copy.erased
  split
  · exact Quiet.writes.tagged
  · exact Tagged.nil

theorem Setup.Start.tagged (h : Setup.Start t k phase m xs)
    (keys : f m = Site.keys) (seed : f (m+1) = Site.seed) (wait : f (m+2) = Site.startWait)
    (aux : f (m+3) = Site.aux) : Tagged t f xs := by
  obtain ⟨u,v,a,x,y,b,c,rfl⟩ := h
  have init : Tagged t f (Setup.initial t k) := by
    unfold Setup.initial
    split
    · exact Quiet.writes.tagged
    · exact Tagged.nil
  apply Tagged.append
  · apply Tagged.append
    · apply Tagged.append
      · apply Tagged.append
        · apply Tagged.append
          · apply Tagged.append
            · exact Tagged.bar (pc := Site.keys) rfl keys
            · exact init
          · exact Tagged.bar (pc := Site.seed) rfl seed
        · exact Signal.tagged
      · exact Tagged.bar (pc := Site.startWait) rfl wait
    · exact Tagged.bar (pc := Site.aux) rfl aux
  unfold Setup.aux
  split
  · exact Quiet.fence.cons Quiet.writes.tagged
  · exact Tagged.nil

private theorem exit_quiet : Quiet ⟨[[.exit]],[]⟩ := by
  intro k j x h
  have hx := Lane.mem_flat h
  simp at hx
  subst x
  simp [Special]

theorem Reset.Finish.tagged (h : Reset.Finish t phase m xs)
    (last : f m = Site.last) (flag : f (m+1) = Site.flag)
    (cleared : f (m+2) = Site.cleared) : Tagged t f xs := by
  obtain ⟨v,ticket,w,reply,u,rfl⟩ := h
  have hw : Tagged t f (Reset.wrote t phase ticket) := by
    unfold Reset.wrote
    split
    · exact Quiet.fence.cons (Quiet.add.cons (Quiet.writes.cons Quiet.fence.tagged))
    · exact Tagged.nil
  have hb : Tagged t f (Reset.bins t) := by
    unfold Reset.bins
    split
    · apply Tagged.quiet
      intro pc r h
      obtain ⟨j,_,he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Quiet.writes
    · exact Tagged.nil
  apply Tagged.append
  · apply Tagged.append
    · apply Tagged.append
      · exact Tagged.bar (pc := Site.last) rfl last
      · exact hw
    · exact Tagged.bar (pc := Site.flag) rfl flag
  rw [Reset.ending]
  apply Tagged.append
  · apply Tagged.append
    · exact Quiet.reads.tagged
    split
    · apply Tagged.append
      · apply Tagged.append
        · exact hb
        · exact Tagged.bar (pc := Site.cleared) rfl cleared
      · unfold Reset.released
        split
        · exact Quiet.fence.cons Quiet.writes.tagged
        · exact Tagged.nil
    · exact Tagged.nil
  · exact exit_quiet.tagged

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Reset.Finish.tagged
