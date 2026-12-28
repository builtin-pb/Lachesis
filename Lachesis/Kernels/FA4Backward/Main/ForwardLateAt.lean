import Kernels.FA4Backward.Main.ForwardEarlyAt

/-! # Both dQ notifications at the late issue cut -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Issuer Load.Feed

private theorem dsSteady (el : lane t = leader D t) (hi : i+1 < work D t) :
    (emitEnd D false (i+1) t)[Pulse.send D t 336 i 0]? = some (.commitBoth t 336) := by
  change (issuedPage D t (i+1))[_]? = _
  simp only [issuedPage,ite_eq_left (show i < work D t-1 by omega),Issuer.turn]
  apply prior_get
  rw [a1208,← List.append_assoc]
  refine getReport el ?_
  simp only [Pulse.send,ite_eq_left hi,a1208,List.length_append,Pulse.reportWidth el]
  omega

private theorem dqSteady (el : lane t = leader D t) (hi : i+1 < work D t) :
    (emitEnd D false (i+1) t)[Pulse.send D t 144 i 0]? = some (.commitBoth t 144) := by
  change (issuedPage D t (i+1))[_]? = _
  simp only [issuedPage,ite_eq_left (show i < work D t-1 by omega),Issuer.turn]
  apply prior_get
  rw [a1208,← List.append_assoc,← List.append_assoc]
  apply prior_get
  refine getReport el ?_
  simp only [Pulse.send,ite_eq_left hi,a1208,List.length_append,Pulse.reportWidth el]
  omega

private theorem dqHit (el : lane t = leader D t) (hi : i < work D t) :
    (emitEnd D false (i+1) t)[Pulse.send D t 144 i 0]? = some (.commitBoth t 144) := by
  rcases (show i+1 ≤ work D t from hi).lt_or_eq with mid|last
  · exact dqSteady el mid
  change (issuedPage D t (i+1))[_]? = _
  simp only [issuedPage,lt_self_iff_false,↓reduceIte,
    show work D t-1 = i by omega,sentLast]
  apply prior_get
  refine getReport el ?_
  simp only [Pulse.send,ite_eq_right (not_lt.mpr last.ge),lastTwo,sentLast,List.length_append,List.length_cons,List.length_nil,Pulse.reportWidth el]
  omega

private theorem dsHit (el : lane t = leader D t) (hi : i < work D t) :
    (emitEnd D false (i+1) t)[Pulse.send D t 336 i 0]? = some (.commitBoth t 336) := by
  rcases (show i+1 ≤ work D t from hi).lt_or_eq with mid|last
  · exact dsSteady el mid
  change (issuedPage D t (i+1))[_]? = _
  simp only [issuedPage,lt_self_iff_false,↓reduceIte,
    show work D t-1 = i by omega,sentLast]
  refine getReport el ?_
  simp only [Pulse.send,ite_eq_right (not_lt.mpr last.ge),lastTwo,sentLast,List.length_append,
    List.length_cons,List.length_nil,Pulse.reportWidth el]
  omega

theorem Clock.products1 (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hi : i < work D t) (port : p = 336 ∨ p = 144) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) i := by
  obtain ⟨u,hu,hw,el,dst,we⟩ := even_sender h
  have live := hi.trans_eq we.symm
  have cut := ctx.emit (b:=false) (i:=i+1) hu hw live
  have eq : Pulse.sendAt D u p i 0 =
      (mmaBook D u).baseAt (i+1) + Pulse.send D u p i 0 := by
    rcases port with rfl|rfl <;> rfl
  have hit : (emitEnd D false (i+1) u)[Pulse.send D u p i 0]? = some (.commitBoth u p) := by
    rcases port with rfl|rfl
    · exact dsHit el live
    exact dqHit el live
  obtain ⟨atJ,paid⟩ := slice (emit_path D hw (i:=i+1) live false) cut hit eq
  intro k hk
  have one : k < 1 := by rcases port with rfl|rfl <;> exact hk
  obtain rfl : k = 0 := by omega
  rw [dst]
  have rank : block t%2 < 2 := by omega
  rcases port with rfl|rfl
  · exact ctx.report (Pulse.ticket336 hu hw el live rank)
      (by decide) hw.2 atJ paid rank
  exact ctx.report (Pulse.ticket144 hu hw el live rank) (by decide) hw.2 atJ paid rank

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.products1
