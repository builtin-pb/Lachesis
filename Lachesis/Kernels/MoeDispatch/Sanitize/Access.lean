import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Observe
import Kernels.MoeDispatch.Sanitize.Trace

/-! # Every global write of sanitize is to the ID array -/

namespace Lachesis.Dispatch.Sanitize
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k : Nat} {e : H.E}

set_option maxRecDepth 5000 in
theorem access (hk : t.1.val/8%6 = 2) (pa : P.Aligned)
    (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val))
    (g : H.Global t i k e) : Access H t i k e := by
  obtain ⟨mem,h⟩ := g.seen pa p.walk
  have hp : S.launches[t.1].d.params.length = 7 := by rw [H.contract.call,hk]; rfl
  simp only [actions,List.mem_append] at mem
  rcases mem with ((m|m)|m)|m
  · exact (h.admission_false m).elim
  · simp only [args,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;>
      rw [eq] at h <;> exact (h.param_false (by omega)).elim
  · split at m
    next live =>
      rcases List.mem_append.mp m with test_|stores
      · simp only [test,trigger,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at test_
        rcases test_ with (⟨_,eq⟩|⟨_,eq⟩)|⟨at_,eq⟩|⟨at_,eq⟩ <;> rw [eq] at h
        · exact (h.invisible rfl).elim
        · exact (h.invisible rfl).elim
        · exact .phase pa p live at_ h.read1.1 h.read1.2
        · exact .count pa p live at_ h.read1.1 h.read1.2
      split at stores
      · contradiction
      next pad =>
        simp only [clear,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at stores
        rcases stores with ⟨at_,eq⟩|⟨at_,eq⟩ <;> rw [eq] at h <;>
          obtain ⟨st,b,hb,z,hz,ev⟩ := h.write
        · obtain rfl : z = 2^32-1 := by interval_cases b <;> simpa using hz.symm
          rw [Nat.mod_eq_of_lt (show 2^32-1 < 2^32 by decide)] at ev
          exact .clear pa p live pad 0 (by decide) b hb at_ st ev
        · obtain rfl : z = 2^32-1 := by interval_cases b <;> simpa using hz.symm
          rw [Nat.mod_eq_of_lt (show 2^32-1 < 2^32 by decide)] at ev
          exact .clear pa p live pad 1 (by decide) b hb at_ st ev
    contradiction
  · rw [(Prod.mk.inj (List.mem_singleton.mp m)).2] at h
    exact (h.invisible rfl).elim

theorem covers (H : History S C)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 2 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    H.Covers 2 (Access H) := by
  intro t i k e hk g
  obtain ⟨P,pa⟩ := aligned t hk
  obtain ⟨p⟩ := trace P hk
  exact access hk pa p g

end Lachesis.Dispatch.Sanitize
