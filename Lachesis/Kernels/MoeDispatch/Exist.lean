import Kernels.MoeDispatch.Launch.Host
import Proofs.Exist.Ended

/-! # A complete admitted execution from safety

Each launch has an injective memory map. Its first eight indices identify
workspaces directly. The remaining indices come from a list of private tensor
numbers with no repetitions. No instruction reads a tensor map.
-/

namespace Lachesis.Dispatch
open Front

variable {a : Calls} {S : Launches}

private theorem ordinary (j r s : Nat) :
    ∀ i k, i < (a.allocations j r s).length → k < (a.allocations j r s).length →
      a.memory j r s i = a.memory j r s k → i = k := by
  have hn : (a.tensors j r s).Nodup := by
    unfold Calls.tensors
    split <;> first | decide | (split <;> decide)
  intro i k hi hk h
  simp only [Calls.allocations, List.length_map, List.length_zipIdx, List.length_append,
    List.length_range] at hi hk
  unfold Calls.memory localMem at h
  split_ifs at h <;> try omega
  have il : i-8 < (a.tensors j r s).length := by omega
  have kl : k-8 < (a.tensors j r s).length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il,
    List.getElem?_eq_getElem kl, Option.getD_some] at h
  have eq : (a.tensors j r s)[i-8] = (a.tensors j r s)[k-8] := by omega
  have := hn.getElem_inj_iff.mp eq
  omega

set_option maxRecDepth 100000 in
private theorem bodies :
    ∀ d ∈ programs, checks d ∧
      d.body.all (fun p => match p.2 with | .cpBulk .. => false | _ => true) = true := by
  intro d hd
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem runs_of_safe (hc : Hosted a S) (ha : S.Admits programs)
    (safe : S.prog.Safe) : Realizable S.prog := by
  refine Launches.realizable ha ?_ (fun d hd => (bodies d hd).1) ?_ ?_ ?_ safe
  · intro d hd
    simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_,prepareText.decoded⟩, ⟨_,kernelText.decoded⟩, ⟨_,sanitizeText.decoded⟩,
      ⟨_,expertText.decoded⟩, ⟨_,stageText.decoded⟩, ⟨_,combineText.decoded⟩]
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have h : S.launches[i] = _ := hc.call ⟨i,hi⟩
    rw [h]
    intro p hp
    cases hp
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have h : S.launches[i] = _ := hc.call ⟨i,hi⟩
    rw [h]
    exact ordinary (a := a) _ _ _
  · intro _ _ _ _ _ _ t s _ _ _ _ guard dw sw dst src sz mb cm two n line
    have noBulk := (bodies _ (ha.2.1 _ (List.getElem_mem t.1.isLt)).1).2
    exact False.elim (Bool.false_ne_true (List.all_eq_true.mp noBulk _ (List.mem_of_getElem? line)))

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.runs_of_safe
