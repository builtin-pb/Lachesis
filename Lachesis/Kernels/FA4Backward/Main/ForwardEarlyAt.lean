import Kernels.FA4Backward.Main.ForwardSlice
import Kernels.FA4Backward.Main.ForwardClearEmit

/-! # Publications of S, dP, dV and dK at the early issue cut -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


open Main.Issuer Main.Bundle Load.Feed

theorem getReport {l : List Act} {pc : Nat}
    (el : lane t = leader D t) (eq : n = l.length+1) :
    (l ++ Issuer.report D t pc p)[n]? = some (.commitBoth t p) := by
  rw [eq]
  apply follow_get
  simp only [Issuer.report,picked,gate,el,↓reduceIte]
  rfl

private theorem initial_score (el : lane t = leader D t) :
    (early0 D t)[Pulse.send D t 64 0 0]? = some (.commitBoth t 64) := by
  unfold early0
  iterate 5 apply prior_get
  refine getReport el ?_
  simp only [Pulse.send,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem steady_score (el : lane t = leader D t) (i : Nat) :
    (earlyTurn D t i)[Pulse.send D t 64 (i+1) 0]? = some (.commitBoth t 64) := by
  unfold earlyTurn a1114
  iterate 7 apply prior_get
  refine getReport el ?_
  simp only [Pulse.send,Nat.succ_ne_zero,↓reduceIte,List.length_append,
    List.length_cons,List.length_nil]
  omega

private theorem initial_grad (el : lane t = leader D t) :
    (early0 D t)[Pulse.send D t 80 0 0]? = some (.commitBoth t 80) := by
  unfold early0
  refine getReport el ?_
  simp only [Pulse.send,Load.Feed.usingTile,↓reduceIte,List.length_append,
    List.length_cons,List.length_nil] <;> omega

private theorem steady_grad (el : lane t = leader D t) (i : Nat) :
    (earlyTurn D t i)[Pulse.send D t 80 (i+1) 0]? = some (.commitBoth t 80) := by
  unfold earlyTurn
  simp only [Pulse.send,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.add_assoc]
  apply follow_get
  refine getReport el ?_
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem firstHalf (el : lane t = leader D t) (hi : i < work D t)
    (port : p = 64 ∨ p = 80) :
    (emitEnd D true i t)[Pulse.send D t p i 0]? = some (.commitBoth t p) := by
  simp only [emitEnd,↓reduceIte]
  cases i with
  | zero => exact port.elim (by rintro rfl; exact initial_score el) (by rintro rfl; exact initial_grad el)
  | succ i =>
    rw [early,ite_eq_left (show i < work D t-1 by omega)]
    rcases port with rfl|rfl
    · exact steady_score el _
    exact steady_grad el _

theorem last_section (h : Active D t) :
    emitEnd D true (work D t) t = earlyLast D t (work D t-1) := by
  have hi := h.tiles.1
  generalize eq : work D t = j
  cases j
  · omega
  simp only [emitEnd,early,eq,Nat.add_sub_cancel,lt_self_iff_false,↓reduceIte]

private theorem finalHalf (h : Active D t) (el : lane t = leader D t)
    (port : p = 112 ∨ p = 120) :
    (emitEnd D true (work D t) t)[Pulse.send D t p 0 0]? = some (.commitBoth t p) := by
  rw [last_section h]
  unfold earlyLast
  rcases port with rfl|rfl
  · iterate 6 apply prior_get
    simp only [Pulse.send,Issuer.report,picked,gate,el,↓reduceIte]
    rfl
  refine getReport el ?_
  simp only [Pulse.send,List.length_append,List.length_cons,List.length_nil]

theorem even_sender (h : Active D t) :
    ∃ u, Active D u ∧ Pulse.issuing u ∧ lane u = leader D u ∧
      block t = block u + block t%2 ∧ work D u = work D t := by
  have same : Pulse.base (Pulse.base (block t)) = Pulse.base (block t) := by
    unfold Pulse.base
    omega
  obtain ⟨u,hu,c,w,el,work⟩ := chosen_at h same (show 12 < 16 by decide)
  unfold Pulse.base at c
  exact ⟨u,hu,⟨w,by omega⟩,el,by omega,work⟩

theorem Clock.products0 (ctx : Clock σ D pos (8*i+2)) (h : Active D t)
    (hi : i < work D t) (port : p = 64 ∨ p = 80) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) i := by
  obtain ⟨u,hu,hw,el,dst,we⟩ := even_sender h
  have live := hi.trans_eq we.symm
  have cut := ctx.emit (b:=true) hu hw live.le
  have eq : Pulse.sendAt D u p i 0 = (mmaBook D u).baseAt i + Pulse.send D u p i 0 := by
    rcases port with rfl|rfl <;> rfl
  obtain ⟨atJ,paid⟩ := slice (emit_path D hw live.le true) cut (firstHalf el live port) eq
  intro k hk
  have one : k < 1 := by rcases port with rfl|rfl <;> exact hk
  obtain rfl : k = 0 := by omega
  rw [dst]
  have rank : block t%2 < 2 := by omega
  rcases port with rfl|rfl
  · exact ctx.report (Pulse.ticket64 hu hw el live rank) (by decide) hw.2 atJ paid rank
  exact ctx.report (Pulse.ticket80 hu hw el live rank) (by decide) hw.2 atJ paid rank

theorem Clock.terminal (ctx : Clock σ D pos (8*work D t+2)) (h : Active D t)
    (port : p = 112 ∨ p = 120) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) 0 := by
  obtain ⟨u,hu,hw,el,dst,we⟩ := even_sender h
  rw [← we] at ctx
  have cut := ctx.emit (b:=true) hu hw le_rfl
  have eq : Pulse.sendAt D u p 0 0 =
      (mmaBook D u).baseAt (work D u) + Pulse.send D u p 0 0 := by
    rcases port with rfl|rfl <;> rfl
  obtain ⟨atJ,paid⟩ := slice (emit_path D hw le_rfl true) cut (finalHalf hu el port) eq
  intro k hk
  have one : k < 1 := by rcases port with rfl|rfl <;> exact hk
  obtain rfl : k = 0 := by omega
  rw [dst]
  have rank : block t%2 < 2 := by omega
  rcases port with rfl|rfl
  · exact ctx.report (Pulse.ticket112 hu hw el rank) (by decide) hw.2 atJ paid rank
  exact ctx.report (Pulse.ticket120 hu hw el rank) (by decide) hw.2 atJ paid rank

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.terminal
#print axioms Lachesis.Backward.Main.Forward.Clock.products0
