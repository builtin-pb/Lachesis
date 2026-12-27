import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Observe
import Kernels.MoeDispatch.Stage.Trace

/-! # All stage accesses are past the expert hand-off -/

namespace Lachesis.Dispatch.Stage
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k : Nat} {e : H.E}

set_option maxHeartbeats 600000 in
theorem access (hk : t.1.val/8%6 = 4) (pa : P.Aligned)
    (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val
      (C.direct (t.1.val/48) (t.1.val%8))) (g : H.Global t i k e) : Access H t i k e := by
  obtain ⟨mem,h⟩ := g.seen pa p.walk
  have hp : S.launches[t.1].d.params.length = 13 := by rw [H.contract.call,hk]; rfl
  have past (lt : entry t.1.val + Site.stageGrid < i) : H.PastGrid e := by
    obtain ⟨_,ev⟩ := g.1
    exact H.past_own ev lt (n := 0) (j := 0)
      (by rw [ownAt,P.agree _ (lt.trans (pa.seen ev)),p.grid]; rfl)
  simp only [actions,List.mem_append] at mem
  rcases mem with (((m|m)|m)|m)|m
  · exact (h.admission_false m).elim
  · simp only [beginGrid,trigger,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at m
    rcases m with (args|⟨_,eq⟩)|⟨at_,eq⟩
    · rcases args with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|
        ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at h <;> first
        | exact (h.param_false (by omega)).elim
        | exact (h.invisible rfl).elim
    · rw [eq] at h
      exact (h.invisible rfl).elim
    · rw [eq] at h
      exact .phase pa p at_ h.read1.1 (past (by unfold Site.stageGrid; omega)) h.read1.2
  · unfold update at m
    split at m
    next zero =>
      obtain ⟨at_,eq⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      rw [eq] at h
      have ev := h.write1.2
      rw [Nat.mod_mod] at ev
      exact .advance pa p zero at_ h.write1.1 (past (by unfold Site.stageGrid; omega)) ev
    contradiction
  · have after_grid : entry t.1.val + Site.stageGrid < after (entry t.1.val) t.2.1.val t.2.2.val := by
      unfold after Site.stageGrid; split <;> omega
    split at m
    · contradiction
    next nd =>
      have staged := Bool.eq_false_iff.mpr nd
      rcases List.mem_append.mp m with read|copies_
      · obtain ⟨at_,eq⟩ := Prod.mk.inj (List.mem_singleton.mp read)
        rw [eq] at h
        exact .count pa p staged at_ h.read1.1 (past (by omega)) h.read1.2
      split at copies_
      next live =>
        obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp copies_
        have bound := List.mem_range.mp ha
        have here : entry t.1.val + Site.stageGrid <
            readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a := by
          unfold readAt; split <;> omega
        simp only [copy,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
        rcases hit with ⟨at_,eq⟩|⟨at_,eq⟩ <;> rw [eq] at h
        · obtain ⟨st,b,hb,ev⟩ := h.read
          exact .source pa p staged live a bound b hb at_ st (past (by omega)) ev
        · obtain ⟨st,b,hb,z,hz,ev⟩ := h.write
          have hz' : z = (p.vs a).get b := by interval_cases b <;> simpa using hz.symm
          subst z
          exact .send pa p staged live a bound b hb at_ st (past (by omega)) ev
      contradiction
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.invisible rfl).elim

theorem covers (H : History S C)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    H.Covers 4 (Access H) := by
  intro t i k e hk g
  obtain ⟨P,pa⟩ := aligned t hk
  obtain ⟨p⟩ := trace P hk
  exact access hk pa p g

end Lachesis.Dispatch.Stage
