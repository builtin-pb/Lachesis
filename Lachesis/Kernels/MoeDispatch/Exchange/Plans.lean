import Kernels.MoeDispatch.Exchange.Update
import Kernels.MoeDispatch.Stage.Plan

/-! # Locating the only two kinds of phase update -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i r m : Nat} {d : Bool}

theorem prepareUpdate (pa : P.Aligned) (p : Prepare.Plan P r 0) (h : i%2 = 0) :
    Updating P i r p.prev := by
  constructor
  · rw [updateRead,ite_eq_left h]
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Prepare.actions,Prepare.update]
  · rw [tickAt,ite_eq_left h,updateWrite,ite_eq_left h]
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Prepare.actions,Prepare.update]
  · intro q k e ev
    have lo := History.Prefix.exit_lower pa ev p.walk
    simp [tickAt,h,Prepare.joinAt,Site.prepareBarrier] at lo ⊢
    omega

theorem stageUpdate (pa : P.Aligned) (p : Stage.Plan P r m 0 0 d) (h : i%2 ≠ 0) :
    Updating P i r p.phase := by
  constructor
  · rw [updateRead,ite_eq_right h]
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Stage.actions,Stage.beginGrid]
  · rw [tickAt,ite_eq_right h,updateWrite,ite_eq_right h]
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Stage.actions,Stage.update]
  · intro q k e ev
    have lo := History.Prefix.exit_lower pa ev p.walk
    simp [Stage.after,Stage.last,tickAt,h] at lo ⊢
    split_ifs at lo <;> omega

theorem updates
    (prepare : ∀ {t : S.Thread} {j r}, r < 8 → t.1.val = launch j 0 r → t.2.2.val = 0 →
      ∃ P : H.Prefix t (fun _ => True), P.Aligned ∧ Nonempty (Prepare.Plan P r 0))
    (stage : ∀ {t : S.Thread} {j r}, r < 8 → t.1.val = launch j 4 r →
      t.2.1.val = 0 → t.2.2.val = 0 → ∃ P : H.Prefix t (fun _ => True), ∃ m d,
      P.Aligned ∧ Nonempty (Stage.Plan P r m 0 0 d)) :
    Updates H := by
  intro t i r hr idx x u
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · obtain ⟨P,pa,⟨p⟩⟩ := prepare (t:=t) (j:=i/2) hr (by simpa [updater,h] using idx) u
    exact ⟨P,p.prev,pa,prepareUpdate pa p h⟩
  · obtain ⟨P,m,d,pa,⟨p⟩⟩ := stage (t:=t) (j:=i/2) hr (by simpa [updater,h] using idx) x u
    exact ⟨P,p.phase,pa,stageUpdate pa p (by omega)⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.updates
