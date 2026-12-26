import Kernels.TopkMask.Shape
import Kernels.TopkMask.BeforeDigits
import Kernels.TopkMask.ResetTape

/-! # The three-block protocol uses one atomic word per group -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {t : S.Thread} {xs : Actions} {m i k phase : Nat}

theorem Window.state {o : Nat} : Window t (stateWord t o) := .heap 0 _

theorem Shaped.signal {pc f n : Nat} {a x y : Val} :
    Shaped t (Signal.actions t pc f n a x y) := by
  unfold Signal.actions
  split
  · exact Shape.fence.cons ((Shape.add .state).cons (Shape.waiting .state rfl).one)
  · exact Shaped.nil

theorem Copy.Handoff.shape (h : Copy.Handoff t i phase m xs) : Shaped t xs := by
  obtain ⟨a,x,y,b,c,rfl⟩ := h
  apply Shaped.append
  · exact (Shaped.signal.append (Shaped.bar (pc := Site.copyWait) rfl)).append (Shaped.bar (pc := Site.copyClear) rfl)
  · unfold Copy.erased
    split
    · exact (Shape.write .state).one
    · exact Shaped.nil

theorem Setup.Start.shape (h : Setup.Start t k phase m xs) : Shaped t xs := by
  obtain ⟨u,v,a,x,y,b,c,rfl⟩ := h
  have init : Shaped t (Setup.initial t k) := by
    unfold Setup.initial
    split
    · apply Shape.one
      apply Shape.writes
      intro fp hf
      change fp ∈ [Lane.sharedWord t 2048,Lane.sharedWord t 2052] at hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl <;> exact .shared _
    · exact Shaped.nil
  apply Shaped.append
  · exact (((((Shaped.bar (pc := Site.keys) rfl).append init).append (Shaped.bar (pc := Site.seed) rfl)).append
      Shaped.signal).append (Shaped.bar (pc := Site.startWait) rfl)).append (Shaped.bar (pc := Site.aux) rfl)
  · unfold Setup.aux
    split
    · exact Shape.fence.cons (Shape.write .state).one
    · exact Shaped.nil

theorem Reset.Finish.shape (h : Reset.Finish t phase m xs) : Shaped t xs := by
  obtain ⟨v,ticket,w,reply,u,rfl⟩ := h
  have hw : Shaped t (Reset.wrote t phase ticket) := by
    unfold Reset.wrote
    split
    · exact Shape.fence.cons ((Shape.add .state).cons
        ((Shape.write .flag).cons Shape.fence.one))
    · exact Shaped.nil
  apply Shaped.append
  · exact ((Shaped.bar (pc := Site.last) rfl).append hw).append (Shaped.bar (pc := Site.flag) rfl)
  rw [Reset.ending]
  apply Shaped.append
  · apply Shaped.append
    · exact (Shape.load .flag).one
    split
    · apply Shaped.append
      · apply Shaped.append
        · unfold Reset.bins
          split
          · intro pc z h
            obtain ⟨a,_,eq⟩ := List.mem_map.mp h
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            exact Shape.write .state
          · exact Shaped.nil
        · exact Shaped.bar (pc := Site.cleared) rfl
      · unfold Reset.released
        split
        · exact Shape.fence.cons (Shape.write .state).one
        · exact Shaped.nil
    · exact Shaped.nil
  · apply Shape.one
    intro k j a ha
    have := Lane.mem_flat ha
    simp at this

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Reset.Finish.shape
