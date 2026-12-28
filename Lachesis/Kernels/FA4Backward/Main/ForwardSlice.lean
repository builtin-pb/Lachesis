import Kernels.FA4Backward.Main.ForwardPayout
import Kernels.FA4Backward.Main.ForwardClearRelay

/-! # Extracting a paid index from a passed prefix -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

variable {a : Act} {f : List Act} {B : Book}

theorem slice (path : List.IsPrefix (through B i f) (Main.actions D t))
    (paid : Passed σ D pos t (B.baseAt i+f.length)) (atJ : f[j]? = some a)
    (eq : n = B.baseAt i+j) :
    (Main.actions D t)[n]? = some a ∧ Passed σ D pos t (n+1) := by
  subst n
  have lt := (List.getElem?_eq_some_iff.mp atJ).1
  refine ⟨?_,paid.less (by omega)⟩
  obtain ⟨xs,eq⟩ := path
  rw [← eq,through,Book.baseAt,← List.length_append,List.append_assoc _ f xs,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left lt,atJ]

theorem Clock.relayPaid (ctx : Clock σ D pos (8*i+7)) (h : Active D t)
    (hw : warp t = 14) (hi : i < work D t) (el : lane t = leader D t) :
    ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block t)) 352) i (block t%2) a := by
  have hit : (front14 D i t)[3]? = some (Relay.notifyPeer t) := by
    simp only [front14,picked,gate,el,↓reduceIte]
    rfl
  obtain ⟨atJ,done⟩ := slice (front14_path D hw hi) (ctx.publish14 h hw hi) hit
    (n:=Pulse.sendAt D t 352 i (block t%2)) rfl
  exact ctx.credit (Pulse.relay_ticket h hw hi el) rfl
    (Pulse.credit (show block t%2 < 2 by omega)) atJ done

theorem Clock.returned14 (ctx : Clock σ D pos (8*(i+1)+5)) (h : Active D t)
    (hw : warp t = 14) (hi : i+1 < work D t) (el : lane t = leader D t) :
    (∃ a, (plan D σ.H pos).arr (.mb (block t) 104) i 0 a) ∧
    (∃ a, (plan D σ.H pos).arr (.mb (Issuer.other t) 104) i 1 a) := by
  have live : i < work D t := by omega
  have ready := ctx.relay h hw live
  constructor
  · have hit : (Relay.step D t i)[9]? = some (Relay.giveLocal t) := by
      simp only [Relay.step,picked,gate,el,hi,↓reduceIte]
      rfl
    have atJ := (Pulse.relay_exact D hw).get (i:=i) (x:=9) live hit
    refine ctx.credit (Pulse.local_ticket h hw hi el) rfl rfl atJ ?_
    exact ready.less ((Pulse.relayBook D t).apart (Nat.lt_succ_self i) (x:=9)
      (List.getElem?_eq_some_iff.mp hit).1)
  have hit : (Relay.step D t i)[5]? = some (Relay.giveBack t) := by
    simp only [Relay.step,picked,gate,el,hi,↓reduceIte]
    rfl
  have atJ := (Pulse.relay_exact D hw).get (i:=i) (x:=5) live hit
  refine ctx.credit (Pulse.back_ticket h hw hi el) rfl rfl atJ ?_
  exact ready.less ((Pulse.relayBook D t).apart (Nat.lt_succ_self i) (x:=5)
    (List.getElem?_eq_some_iff.mp hit).1)

theorem Clock.returnAll (ctx : Clock σ D pos (8*(i+1)+5)) (h : Active D t)
    (hi : i+1 < work D t) : (plan D σ.H pos).Full Word.mode (.mb (block t) 104) i := by
  intro k hk
  change k < 2 at hk
  interval_cases k
  · obtain ⟨u,hu,c,w,el,eq⟩ := chosen_at h (c:=block t) rfl (show 14 < 16 by decide)
    rw [← c]
    exact (ctx.returned14 hu w (hi.trans_eq eq.symm) el).1
  have same : Pulse.base (Pulse.peer (block t)) = Pulse.base (block t) := by
    unfold Pulse.peer Pulse.base; omega
  obtain ⟨u,hu,c,w,el,eq⟩ := chosen_at h same (show 14 < 16 by decide)
  have other : Issuer.other u = block t := by
    unfold Issuer.other Issuer.rank
    unfold Pulse.peer Pulse.base at c
    omega
  rw [← other]
  exact (ctx.returned14 hu w (hi.trans_eq eq.symm) el).2

theorem Clock.retired (ctx : Clock σ D pos (8*(i+1)+7)) (h : Active D t)
    (hw : warp t < 4) (hi : i < work D t) (el : lane t = leader D t) :
    ∃ a, (plan D σ.H pos).arr (.mb (Pulse.base (block t)) 152) i (4*(block t%2)+warp t) a := by
  have hit : (Reduce.iteration D t i)[10]? =
      some (.signal (sharedBytes (Pulse.base (block t)) 152 8) .cluster .relaxed 0) := by
    simp only [Reduce.iteration,Reduce.retire,Reduce.release,Reduce.loadActs,picked,gate,
      el,↓reduceIte]
    rfl
  have atJ := (Pulse.reduce_exact D hw).get (i:=i) (x:=10) hi hit
  refine ctx.credit (Pulse.reduce_ticket h hw hi el) rfl
    (Pulse.credit (show 4*(block t%2)+warp t < 8 by omega)) atJ ?_
  have lt := (Pulse.reduceBook D t).apart (Nat.lt_succ_self i) (x:=10)
    (List.getElem?_eq_some_iff.mp hit).1
  exact (ctx.retire h hw hi).less lt

theorem Clock.relayAll (ctx : Clock σ D pos (8*i+7)) (h : Active D t)
    (even : block t%2 = 0) (hi : i < work D t) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) 352) i := by
  intro k hk
  change k < 2 at hk
  have same : Pulse.base (block t+k) = Pulse.base (block t) := by unfold Pulse.base; omega
  obtain ⟨u,hu,c,w,el,eq⟩ := chosen_at h same (show 14 < 16 by decide)
  simpa only [c,show (block t+k)%2 = k by omega,same,show Pulse.base (block t) = block t by
    unfold Pulse.base; omega] using ctx.relayPaid hu w (hi.trans_eq eq.symm) el

theorem Clock.retiredAll (ctx : Clock σ D pos (8*(i+1)+7)) (h : Active D t)
    (even : block t%2 = 0) (hi : i < work D t) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) 152) i := by
  intro k hk
  change k < 8 at hk
  have same : Pulse.base (block t+k/4) = Pulse.base (block t) := by unfold Pulse.base; omega
  obtain ⟨u,hu,c,w,el,eq⟩ := chosen_at h same (show k%4 < 16 by omega)
  have all := ctx.retired hu (show warp u < 4 by omega) (hi.trans_eq eq.symm) el
  rw [show 4*(block u%2)+warp u = k by omega,c,same,
    show Pulse.base (block t) = block t by unfold Pulse.base; omega] at all
  exact all

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.retiredAll
