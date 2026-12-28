import Kernels.FA4Backward.Main.PulseLabel
import Kernels.FA4Backward.Main.LoadReadTail

/-! # The dS relay and dQ credit senders -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

theorem credit {k c : Nat} (lt : k < c) :
    (Ring.Mode.ring c []).upd k = .mb 1 0 := by simp [Ring.Mode.upd,lt]

theorem relay_test (hw : warp t = 14) (hi : i < work D t) :
    Series D t 344 (fun m => (relayBook D t).baseAt (m-1)) (i+1) := by
  apply leading (relay_exact D hw) hi
  intro j _
  simp only [relayBook,Relay.step,List.getElem?_cons_zero,Feed.consume_parity]
  rfl

theorem reduce_test (hw : warp t < 4) (hi : i < work D t) :
    Series D t 144 (fun m => (reduceBook D t).baseAt (m-1)) (i+1) := by
  apply leading (reduce_exact D hw) hi
  intro j _
  simp only [reduceBook,Reduce.iteration,Reduce.loadActs,Issuer.waitAt,Feed.consume_parity]
  rfl

theorem relay_ticket (h : Active D t) (hw : warp t = 14) (hi : i < work D t)
    (el : lane t = leader D t) :
    Ticket D t 352 (base (block t)) i (block t%2) := by
  refine ⟨⟨⟨h,by decide,show block t%2 < 2 by omega,fun _ => by unfold base; omega,
    show block t = base (block t)+block t%2 by unfold base; omega,hw,el⟩,hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · intro _ more
    change 3 < (Relay.step D t i).length
    simp [Relay.step,picked,gate,el,more]
  apply (relay_test hw hi).checked (by decide)
  change (relayBook D t).baseAt i < (relayBook D t).baseAt i+3
  omega

theorem reduce_ticket (h : Active D t) (hw : warp t < 4) (hi : i < work D t)
    (el : lane t = leader D t) :
    Ticket D t 152 (base (block t)) i (4*(block t%2)+warp t) := by
  refine ⟨⟨⟨h,by decide,show 4*(block t%2)+warp t < 8 by omega,
    fun _ => by unfold base; omega,?_,?_,el⟩,hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · change block t = base (block t)+(4*(block t%2)+warp t)/4
    unfold base; omega
  · change warp t = (4*(block t%2)+warp t)%4
    omega
  · intro _ _
    change 10 < (Reduce.iteration D t i).length
    simp only [Reduce.iteration,Reduce.retire,Reduce.release,Reduce.loadActs,picked,gate,el,
      ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
    omega
  apply (reduce_test hw hi).checked (by decide)
  change (reduceBook D t).baseAt i < (reduceBook D t).baseAt i+10
  omega

def slot336 (D : Setup S) (t : S.Thread) (i : Nat) :=
  1 + (picked D t 173 [fixed residentRelease,Relay.notifyPeer t]).length +
    (gate (i+1 < work D t) (picked D t 179 [Relay.giveBack t])).length

def at336 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (relayBook D t).baseAt (j-1) + slot336 D t (j-1)

theorem seen336 (hw : warp t = 14) (hi : i ≤ work D t) (lo : 0 < i) :
    Series D t 336 (at336 D t) i := by
  refine series (turn:=fun j => j-1) (slot:=fun j => slot336 D t (j-1))
    (relay_exact D hw) ?_ ?_
  · intro j hj bot
    refine ⟨show j-1 < work D t by omega,?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [relayBook,Relay.step,slot336,
      Feed.consume_parity]
    rw [show ∀ x y : Nat, 1 + x + y = x+y+1 by intros; omega]
    rw [List.getElem?_cons_succ]
    apply Feed.prior_get
    rw [← List.length_append,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  intros
  omega

theorem back_ticket (h : Active D t) (hw : warp t = 14) (hi : i+1 < work D t)
    (el : lane t = leader D t) :
    Ticket D t 104 (Issuer.other t) i 1 := by
  refine ⟨⟨⟨h,by decide,by decide,fun e => False.elim (by revert e; decide),
    ?_,hw,el⟩,hi,fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · change block t = peer (Issuer.other t)
    unfold peer base Issuer.other Issuer.rank
    omega
  · intro _ _
    change 5 < (Relay.step D t i).length
    simp [Relay.step,picked,gate,el,hi]
  apply (relay_test hw (show i < work D t by omega)).checked (by decide)
  change (relayBook D t).baseAt i < (relayBook D t).baseAt i+5
  omega

theorem local_ticket (h : Active D t) (hw : warp t = 14) (hi : i+1 < work D t)
    (el : lane t = leader D t) :
    Ticket D t 104 (block t) i 0 := by
  refine ⟨⟨⟨h,by decide,by decide,fun e => False.elim (by revert e; decide),
    rfl,hw,el⟩,hi,fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · intro _ _
    change 9 < (Relay.step D t i).length
    simp [Relay.step,picked,gate,el,hi]
  apply (seen336 hw hi.le (by omega)).checked (by decide)
  change (relayBook D t).baseAt i + slot336 D t i < (relayBook D t).baseAt i+9
  simp [slot336,picked,gate,el,hi]

theorem relay (h : Active D t) (hw : warp t = 14) :
    Labeled D t (lead D t).length (Relay.program D t) := by
  refine Tagged.loop (b:=relayBook D t) (k:=work D t) ?_
  intro i hi
  change Labeled D t _ (Relay.step D t i)
  refine Tagged.cons (.inr ((relay_test hw hi).label (i:=i%2) (by decide)
    rfl (Feed.consume_parity _))) (Tagged.append (Tagged.append (Tagged.append ?_ ?_) ?_) ?_)
  · refine Tagged.cons (.inl .elect) (Tagged.optional fun el =>
      Tagged.cons (.inl .fence) (Tagged.one ?_))
    exact .post (relay_ticket h hw hi el) rfl (credit (show block t%2 < 2 by omega)) (.inr rfl)
  · refine Tagged.optional fun more => Tagged.chosen fun el => ?_
    simp only [picked,gate,el,↓reduceIte,List.length_cons,List.length_nil]
    exact .post (back_ticket h hw more el) rfl rfl (.inr rfl)
  · refine Tagged.one ((seen336 hw hi (by omega)).label (i:=i%2) (by decide)
      ?_ (Feed.consume_parity _))
    simp only [at336,slot336,Nat.succ_sub_one,List.length_append,Nat.add_assoc]
  refine Tagged.optional fun more =>
    Tagged.cons (.inl .elect) (Tagged.optional fun el =>
      Tagged.cons (.inl .fence) (Tagged.one ?_))
  simp only [List.length_append,picked,gate,more,el,↓reduceIte,List.length_cons,List.length_nil]
  exact .post (local_ticket h hw more el) rfl rfl (.inl ⟨rfl,rfl⟩)

theorem reduce (h : Active D t) (hw : warp t < 4) :
    Labeled D t (lead D t).length (Reduce.program D t) := by
  unfold Reduce.program Reduce.trailer
  refine Tagged.append (Tagged.clear (Off.cons .bar (Off.cons .broadcast
    (Off.one .broadcast)))) (Tagged.append ?_ (Tagged.clear (Off.append
      (Off.optional (Off.one .wait)) (Off.cons .bar (Off.cons .wait
        (Off.cons .bar (Off.one .exit)))))))
  rw [← List.length_append]
  refine Tagged.loop (b:=reduceBook D t) (k:=work D t) ?_
  intro i hi
  change Labeled D t _ (Reduce.iteration D t i)
  unfold Reduce.iteration Reduce.loadActs Reduce.retire Reduce.release picked
  refine Tagged.append (Tagged.append (Tagged.cons
    (.inr ((reduce_test hw hi).label (i:=i%2) (by decide) rfl (Feed.consume_parity _)))
    (Tagged.clear (Off.cons .fence (Off.cons .tcLoad (Off.one .tcLoad))))) ?_) ?_
  · refine Tagged.cons (.inl .tcWait) (Tagged.cons (.inl .fence)
      (Tagged.cons (.inl .warpBarrier) (Tagged.cons (.inl .fence)
        (Tagged.cons (.inl .fence) (Tagged.chosen fun el => ?_)))))
    exact .post (reduce_ticket h hw hi el) rfl
      (credit (show 4*(block t%2)+warp t < 8 by omega)) (.inr rfl)
  apply Tagged.clear
  intro a ha
  obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp ha
  exact Off.reduceStrip (j:=j) a hz

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.relay
#print axioms Lachesis.Backward.Main.Pulse.reduce
