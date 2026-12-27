import Kernels.MoeDispatch.Sample
import Kernels.MoeDispatch.Text

namespace Lachesis.Dispatch
open Front

def real := sample.program

def fits (ds : List KDecoded) : Bool :=
  let gs := (real ds).launches
  !gs.isEmpty && (gs.all fun g => g.ℓ.checkAdmits g.d && g.d.V.vars.all (·.space != .global)) &&
  gs.zipIdx.all fun (g,k) =>
    (g.prereqs.all fun p => decide (p < k) &&
      gs[p]?.all fun q => q.inFlight.all (g.prereqs.contains ·)) &&
    (g.inFlight.all fun p => decide (p < k) &&
      gs[p]?.all fun q => q.device == g.device && q.inFlight.all (g.inFlight.contains ·))

theorem admits (ds : List KDecoded) (h : fits ds = true) : (real ds).Admits ds := by
  simp only [fits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨hne, hlaunch⟩, horder⟩ := h
  refine ⟨hne, fun g hg => ?_, fun k g hk => ?_⟩
  · have ⟨hok, hv⟩ := hlaunch g hg
    refine ⟨?_, KLaunch.admits_of_check hok, hv, ?_⟩
    · simp only [real, Calls.program, List.mem_flatMap, List.mem_map] at hg
      obtain ⟨j, -, ⟨d,s⟩,hd, r, -, rfl⟩ := hg
      exact List.fst_mem_of_mem_zipIdx hd
    · simp only [real, Calls.program, List.mem_flatMap, List.mem_map] at hg
      obtain ⟨j, -, ⟨d,s⟩,_, r, -, rfl⟩ := hg
      refine ⟨fun i A hA => ?_, by simp [Calls.run]⟩
      change (sample.allocations j r s)[i]? = some A at hA
      rw [Calls.allocations, List.getElem?_map, Option.map_eq_some_iff] at hA
      obtain ⟨⟨⟨b,n⟩,k⟩,h,rfl⟩ := hA
      rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at h
      obtain ⟨p,_,he⟩ := h
      cases he
      rw [Nat.zero_add]
      rfl
  · have ho := horder (g,k) (List.mk_mem_zipIdx_iff_getElem?.2 hk)
    refine ⟨fun p hp => ⟨(ho.1 p hp).1, fun q hq => ?_⟩, fun p hp => ⟨(ho.2 p hp).1, fun q hq => ?_⟩⟩
    · have he := (ho.1 p hp).2
      simp [hq] at he
      exact fun _ hi => he _ hi
    · have he := (ho.2 p hp).2
      simp [hq] at he
      exact ⟨he.1, fun _ hi => he.2 _ hi⟩

set_option maxHeartbeats 4000000 in
theorem real_is : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (real ds).Admits ds ∧ Contract (real ds) ds := by
  exact ⟨programs, texts_read, admits _ (by decide +kernel), sample, sample_valid, rfl⟩

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.real_is
