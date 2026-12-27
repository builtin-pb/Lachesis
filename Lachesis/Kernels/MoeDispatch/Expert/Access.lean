import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Observe
import Kernels.MoeDispatch.Expert.Trace

/-! # The expert accesses the dispatch area and the supplied output -/

namespace Lachesis.Dispatch.Expert
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k : Nat} {e : H.E}

theorem access (hk : t.1.val/8%6 = 3) (pa : P.Aligned)
    (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val)
      (C.direct (t.1.val/48) (t.1.val%8))) (g : H.Global t i k e) : Access H t i k e := by
  obtain ⟨mem,h⟩ := g.seen pa p.walk
  have hp : S.launches[t.1].d.params.length = 4 := by rw [H.contract.call,hk]; rfl
  simp only [actions,List.mem_append] at mem
  rcases mem with ((((m|m)|m)|m)|m)|m
  · exact (h.admission_false m).elim
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.invisible rfl).elim
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.param_false (by omega)).elim
  · unfold receive at m
    split at m
    next live =>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨_,eq⟩|⟨at_,eq⟩ <;> rw [eq] at h
      · exact (h.param_false (by omega)).elim
      obtain ⟨st,b,hb,ev⟩ := h.read
      exact .input pa p live b hb at_ st ev
    contradiction
  · simp only [send,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,eq⟩|⟨_,eq⟩|⟨at_,eq⟩|⟨at_,eq⟩ <;> rw [eq] at h
    · exact (h.param_false (by omega)).elim
    · exact (h.param_false (by omega)).elim
    · obtain ⟨st,b,hb,ev⟩ := h.read
      exact .source pa p b hb at_ st ev
    · obtain ⟨st,b,hb,z,hz,ev⟩ := h.write
      have hz' : z = p.y.get b := by interval_cases b <;> simpa using hz.symm
      subst z
      exact .send pa p b hb at_ st ev
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.invisible rfl).elim

theorem covers (H : History S C)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    H.Covers 3 (Access H) := by
  intro t i k e hk g
  obtain ⟨P,pa⟩ := aligned t hk
  obtain ⟨p⟩ := trace P hk
  exact access hk pa p g

end Lachesis.Dispatch.Expert
