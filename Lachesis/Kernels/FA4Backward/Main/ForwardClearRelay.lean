import Kernels.FA4Backward.Main.ForwardClock
import Kernels.FA4Backward.Main.ForwardLoops
import Kernels.FA4Backward.Main.PulseRelay

/-! # dQ retirement and the exchange relay each need one phase per turn -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


theorem Clock.start (ctx : Clock σ D pos r) (h : Active D t)
    {B : Book} {l : List Act} (book : B.Exact (Main.actions D t))
    (eq : B.pre = lead D t ++ l) (off : ∀ a ∈ l, Off Init.offsets t a)
    (lt : i < B.pre.length) (poll : PollAt D t i) : ¬Stopped σ D t (pos t) i := by
  by_cases lo : i < (lead D t).length
  · exact ctx.opened t h _ lo
  rw [eq,List.length_append] at lt
  refine walk_clear (Tagged.clear off) ?_ (le_of_not_gt lo) lt poll
  intro j a hj
  obtain ⟨xs,hx⟩ := book
  rw [hx,eq,List.append_assoc,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1,hj]

theorem Clock.report14 (ctx : Clock σ D pos (8*i+7)) (h : Active D t)
    (hw : warp t = 14) (hi : i < work D t) :
    Clear σ D pos t ((Pulse.relayBook D t).baseAt i) (front14 D i t) := by
  refine Tagged.cons (.inr (ctx.pulse h (.relay i hw) hi (by simp)
    (Pulse.relay_test hw hi).hit ?_ rfl)) (Tagged.cons (.inl .elect)
      (Tagged.optional fun _ => Tagged.cons (.inl .fence) (Tagged.one .post)))
  intro j h
  simp only [due]
  omega

theorem Clock.turn14 (ctx : Clock σ D pos (8*(i+1)+5)) (h : Active D t)
    (hw : warp t = 14) (hi : i < work D t) :
    Clear σ D pos t ((Pulse.relayBook D t).baseAt i) (Relay.step D t i) := by
  have eq : Relay.step D t i = front14 D i t ++
      gate (i+1 < work D t) (picked D t 179 [Relay.giveBack t]) ++
      [Act.poll (sharedBytes (block t) 336 8) .cluster (Phase.odd .parity (i%2))] ++
      gate (i+1 < work D t) (picked D t 185 [fixed Relay.proxy,Relay.giveLocal t]) := by
    simp only [Relay.step,front14,List.cons_append]
  rw [eq]
  refine Tagged.append (Tagged.append (Tagged.append
    ((ctx.lower (s:=8*i+7) (by omega)).report14 h hw hi)
      (Tagged.optional fun _ => Tagged.chosen fun _ => .post))
    (Tagged.one (ctx.pulse h (.home i hw) hi (by simp)
      (Pulse.seen336 hw hi (by omega)).hit ?_ ?_)))
    (Tagged.optional fun _ => Tagged.cons (.inl .elect)
      (Tagged.optional fun _ => Tagged.cons (.inl .fence) (Tagged.one .post)))
  · intro j hj
    simp only [due]
    omega
  simp only [checkAt,Pulse.at336,Pulse.slot336,front14,Nat.add_sub_cancel,List.length_append,
    List.length_cons]
  omega

theorem Clock.publish14 (ctx : Clock σ D pos (8*i+7)) (h : Active D t)
    (hw : warp t = 14) (hi : i < work D t) :
    Passed σ D pos t (edgeAt (Pulse.relayBook D) i (front14 D i) t) := by
  refine cross ctx.before ctx.emb (front14_band D i)
    (fun {_} _ w => front14_path D w.1 w.2)
    (fun {_} hu _ _ lt _ => ctx.opened _ hu _ lt) ?_
    (fun {_} hu w => ctx.report14 hu w.1 w.2) h ⟨hw,hi⟩
  intro u hu w j hj
  have lo : i < work D u := w.2
  exact (ctx.lower (s:=8*(j+1)+5) (by omega)).turn14 hu w.1 (by omega)

theorem Clock.relay (ctx : Clock σ D pos (8*(i+1)+5)) (h : Active D t)
    (hw : warp t = 14) (hi : i < work D t) :
    Passed σ D pos t ((Pulse.relayBook D t).baseAt (i+1)) := by
  refine cross ctx.before ctx.emb (relay_band D (i+1))
    (fun {_} _ w => through_all (Pulse.relay_exact D w.1) w.2)
    (fun {_} hu _ _ lt _ => ctx.opened _ hu _ lt) ?_
    (fun {_} _ _ => Tagged.empty) h ⟨hw,hi⟩
  intro u hu w j hj
  have lo : j < work D u := lt_of_lt_of_le hj w.2
  exact (ctx.lower (s:=8*(j+1)+5) (by omega)).turn14 hu w.1 lo

theorem Clock.retire (ctx : Clock σ D pos (8*(i+1)+7)) (h : Active D t)
    (hw : warp t < 4) (hi : i < work D t) :
    Passed σ D pos t ((Pulse.reduceBook D t).baseAt (i+1)) := by
  refine cross ctx.before ctx.emb (reduce_band D (i+1))
    (fun {_} _ w => through_all (Pulse.reduce_exact D w.1) w.2)
    (fun {_} hu w _ lt poll => ctx.start hu (Pulse.reduce_exact D w.1)
      (l:=Reduce.start _) rfl (Off.cons .bar (Off.cons .broadcast (Off.one .broadcast))) lt poll)
    ?_ (fun {_} _ _ => Tagged.empty) h ⟨hw,hi⟩
  intro u hu w j hj
  have lo : j < work D u := lt_of_lt_of_le hj w.2
  change Clear σ D pos u _ (Reduce.iteration D u j)
  unfold Reduce.iteration Reduce.loadActs Reduce.retire Reduce.release
  refine Tagged.append (Tagged.append (Tagged.cons
    (.inr (ctx.pulse hu (.query j w.1) lo (by simp) (Pulse.reduce_test w.1 lo).hit ?_ rfl))
    (Tagged.clear (Off.cons .fence (Off.cons .tcLoad (Off.one .tcLoad))))) ?_) ?_
  · intro l eq
    simp only [due]
    omega
  · exact Tagged.cons (.inl .tcWait) (Tagged.cons (.inl .fence)
      (Tagged.cons (.inl .warpBarrier) (Tagged.cons (.inl .fence)
        (Tagged.cons (.inl .fence) (Tagged.chosen fun _ => .post)))))
  apply Tagged.clear
  intro a ha
  obtain ⟨q,_,hz⟩ := List.mem_flatMap.mp ha
  exact Off.reduceStrip (j:=q) a hz

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.relay
#print axioms Lachesis.Backward.Main.Forward.Clock.retire
