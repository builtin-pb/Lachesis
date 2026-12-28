import Kernels.FA4Backward.Main.ForwardStatAt

/-! # Peer expectation and completion, local vote at +344 -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Compute

private theorem double (hi : i < work D t)
    (tx : tid t%256 = 0) (k : Nat) :
    (statEnd D false i t)[Pulse.send D t 344 i k]? = (a2743 t)[if k = 0 then 2 else if k = 1 then 1 else 3]? := by
  rw [statEnd,ite_eq_right hi.ne,ite_eq_right (by decide)]
  rw [Compute.iteration,Compute.send,← List.append_assoc,a2740,gate,ite_eq_left tx]
  rw [Pulse.send,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem Clock.delivered (ctx : Clock σ D pos (8*i+6)) (h : Active D t)
    (hi : i < work D t) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) 344) i := by
  intro k hk
  change k < 3 at hk
  by_cases vote : k = 1
  · subst k
    obtain ⟨u,hu,c,w,l,eq⟩ := member_at h (c:=block t) rfl (show 8 < 16 by decide)
      (show 0 < 32 by decide)
    have hw : 4 ≤ warp u ∧ warp u < 12 := ⟨by omega,by omega⟩
    have tx : tid u%256 = 0 := by unfold warp at w; unfold lane at l; omega
    have ht := hi.trans_eq eq.symm
    have hit : (statEnd D false i u)[Pulse.send D u 344 i 1]? =
        some (.signal (sharedBytes (block u) 344 8) .cta .release 0) :=
      double ht tx 1
    obtain ⟨atJ,done⟩ := slice (stat_path D ⟨hw,ht.le⟩ false)
      (ctx.stat (b:=false) hu hw ht.le) hit (n:=Pulse.sendAt D u 344 i 1) rfl
    rw [← c]
    exact ctx.credit (Pulse.local_vote hu hw ht tx) rfl rfl atJ done
  have same : Pulse.base (Pulse.peer (block t)) = Pulse.base (block t) := by
    unfold Pulse.peer Pulse.base; omega
  obtain ⟨u,hu,c,w,l,eq⟩ := member_at h same (show 8 < 16 by decide) (show 0 < 32 by decide)
  have other : Issuer.other u = block t := by
    unfold Issuer.other Issuer.rank
    unfold Pulse.peer Pulse.base at c
    omega
  have hw : 4 ≤ warp u ∧ warp u < 12 := ⟨by omega,by omega⟩
  have tx : tid u%256 = 0 := by unfold warp at w; unfold lane at l; omega
  have ht := hi.trans_eq eq.symm
  have paid := ctx.stat (b:=false) hu hw ht.le
  have start := stat_path D ⟨hw,ht.le⟩ false
  rw [← other]
  rcases (show k = 0 ∨ k = 2 by omega) with rfl|rfl
  · have hit : (statEnd D false i u)[Pulse.send D u 344 i 0]? =
        some (.signal (sharedBytes (Issuer.other u) 344 8) .cluster .relaxed 16384) :=
      double ht tx 0
    obtain ⟨atJ,done⟩ := slice start paid hit (n:=Pulse.sendAt D u 344 i 0) rfl
    exact ctx.credit (Pulse.exchanged hu hw ht tx (.inl rfl)) rfl rfl atJ done
  have hit : (statEnd D false i u)[Pulse.send D u 344 i 2]? = some (Compute.copy u) :=
    double ht tx 2
  obtain ⟨atJ,done⟩ := slice start paid hit (n:=Pulse.sendAt D u 344 i 2) rfl
  exact ctx.sendDS (Pulse.exchanged hu hw ht tx (.inr rfl)) atJ done

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.delivered
