import Kernels.MoeDispatch.Area.Control
import Kernels.MoeDispatch.Done.Arrival
import Kernels.MoeDispatch.Private.Safe
import Kernels.MoeDispatch.Combine.Aligned
import Kernels.MoeDispatch.Combine.Coverage

/-! # Every possible global source carries a number

The host initializes every allocation byte. Ordinary stores have a
numeric operand by construction. Only the two atomic updates need
a separate argument. Both have a preceding reset, so the counter
history determines their written values even in a prefix.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C) {t : S.Thread}
    {i k m b : Nat} {route : Combine.Router}

private theorem initial_number {e : H.E} (ini : H.X.IsInit e) (hit : H.X.In e (byte m b)) :
    ∃ n, H.X.wv e = .num n := by
  obtain ⟨l,x,ev⟩ := ini
  rw [In,fp,ev,List.mem_singleton] at hit
  subst l
  obtain ⟨v,hv⟩ : ∃ v, S.init m b = some v := by rw [H.contract.program]; exact ⟨_,rfl⟩
  rw [wv,ev,H.graph.initial_value ev]
  simp [byte,Launches.prog,hv]

variable (R : H.Ready) (D : H.Sends) (A : Combine.Replay H route) {e : H.E}
include R D

private theorem dispatch_number (hk : t.1.val/8%6 = 1) (g : H.Global t i k e) :
    ∃ n, H.X.wv e = .num n := by
  have hr : t.1.val%8 < 8 := by omega
  have idx : t.1.val = Dispatch.launch (t.1.val/48) 1 (t.1.val%8) := by
    unfold Dispatch.launch; omega
  cases D.access hk g with
  | add _ _ won _ stage ev =>
    subst k
    have hq := Send.rank_lt won.1
    have inc : Increment H (t.1.val/48) (t.1.val%8)
        (At.sent (Send.rank ((D.plan t hk).a.lane.expert t.2.2.val))) .relaxed e :=
      ⟨t,i,_,idx,D.past hk g,ev⟩
    exact ⟨_,(((D.counters R).sentWord hr hq).value inc).2⟩
  | finish act =>
    cases act with
    | done _ _ _ stage ev =>
      subst k
      have inc : Increment H (t.1.val/48) (t.1.val%8) At.done .release e :=
        ⟨t,i,_,idx,D.past hk g,ev⟩
      exact ⟨_,(((D.counters R).doneWord hr).value inc).2⟩
    | _ => rename_i ev; rw [wv,acc?,ev]; exact ⟨_,rfl⟩
  | _ => rename_i ev; rw [wv,acc?,ev]; exact ⟨_,rfl⟩

include A

private theorem global_number (g : H.Global t i k e) : ∃ n, H.X.wv e = .num n := by
  have bound := Nat.mod_lt (t.1.val/8) (by decide : 0 < 6)
  generalize hk : t.1.val/8%6 = s at bound
  interval_cases s
  · cases R.prepares hk g <;> rename_i ev <;> rw [wv,acc?,ev] <;> exact ⟨_,rfl⟩
  · exact H.dispatch_number R D hk g
  · cases R.sanitizes hk g <;> rename_i ev <;> rw [wv,acc?,ev] <;> exact ⟨_,rfl⟩
  · cases R.experts hk g <;> rename_i ev <;> rw [wv,acc?,ev] <;> exact ⟨_,rfl⟩
  · cases R.stages hk g <;> rename_i ev <;> rw [wv,acc?,ev] <;> exact ⟨_,rfl⟩
  · cases (A.path t hk).access (A.aligned R hk) hk g <;>
      rename_i ev <;> rw [wv,acc?,ev] <;> exact ⟨_,rfl⟩

theorem global_fed (l : Location) (hg : H.X.space l = .global) : H.X.FedAt l := by
  intro a w rd ni _ hit _ mem
  left
  obtain ⟨m,b,rfl⟩ := H.global_byte ni (.inl rd) hit hg
  by_cases init : H.X.IsInit w
  · exact H.initial_number init mem
  obtain ⟨_,_,_,g⟩ := H.byte_event init mem
  exact H.global_number R D A g

theorem fed : H.X.Fed := by
  intro l
  by_cases hg : H.X.space l = .global
  · exact H.global_fed R D A l hg
  exact (H.private_safe R D A l hg).2

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.fed
