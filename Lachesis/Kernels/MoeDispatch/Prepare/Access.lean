import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Observe
import Kernels.MoeDispatch.Prepare.Trace

/-! # Only the leader advances phase and clears done -/

namespace Lachesis.Dispatch.Prepare
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k : Nat} {e : H.E}

theorem access (hk : t.1.val/8%6 = 0) (pa : P.Aligned)
    (p : Plan P (t.1.val%8) t.2.2.val) (g : H.Global t i k e) : Access H t i k e := by
  obtain ⟨mem,h⟩ := g.seen pa p.walk
  have hp : S.launches[t.1].d.params.length = 5 := by rw [H.contract.call,hk]; rfl
  have past (lt : entry t.1.val + Site.prepareGrid < i) : H.PastGrid e := by
    obtain ⟨_,ev⟩ := g.1
    exact H.past_own ev lt (n := 0) (j := 0)
      (by rw [ownAt,P.agree _ (lt.trans (pa.seen ev)),p.grid]; rfl)
  simp only [actions,List.mem_append] at mem
  rcases mem with ((((m|m)|m)|m)|m)|m
  · exact (h.admission_false m).elim
  · simp only [beginGrid,trigger,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at m
    rcases m with (⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩)|⟨_,eq⟩ <;>
      rw [eq] at h <;> first
      | exact (h.param_false (by omega)).elim
      | exact (h.invisible rfl).elim
  · unfold update at m
    split at m
    next zero =>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨at_,eq⟩ | ⟨at_,eq⟩ | ⟨at_,eq⟩ <;> rw [eq] at h
      · exact .previous pa p zero at_ h.read1.1 (past (by unfold Site.prepareGrid; omega)) h.read1.2
      · have he := h.write1.2
        rw [Nat.mod_mod] at he
        exact .advance pa p zero at_ h.write1.1 (past (by unfold Site.prepareGrid; omega)) he
      · exact .done pa p zero at_ h.write1.1 (past (by unfold Site.prepareGrid; omega)) h.write1.2
    contradiction
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact h.barrier_false.elim
  · have earlier : entry t.1.val + Site.prepareGrid < joinAt (entry t.1.val) t.2.2.val := by
      unfold joinAt Site.prepareGrid Site.prepareBarrier
      split <;> omega
    simp only [clear,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨at_,eq⟩ | ⟨at_,eq⟩ | ⟨at_,eq⟩ <;> rw [eq] at h
    · exact .sent pa p at_ h.write1.1 (past (by omega)) h.write1.2
    · exact .phase pa p at_ h.read1.1 (past (by omega)) h.read1.2
    · exact .received pa p at_ h.write1.1 (past (by omega)) h.write1.2
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.invisible rfl).elim

theorem covers (H : History S C)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    H.Covers 0 (Access H) := by
  intro t i k e hk g
  obtain ⟨P,pa⟩ := aligned t hk
  obtain ⟨p⟩ := trace P hk
  exact access hk pa p g

end Lachesis.Dispatch.Prepare
