import Kernels.AllReduce.Exist.Count
import Kernels.AllReduce.Exist.Maps
import Kernels.AllReduce.Exist.Memory
import Proofs.Exist.Ended

/-! # Realizability of the sixteen launches per call

The norm's barrier count is computed from the CTA width. Supply its proof for both versions of the launch environment, before and after adding the multicast address. The host mapping gives disjoint ordinary allocation numbers within each launch. -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls}

set_option maxRecDepth 100000 in
private theorem lines : ∀ d ∈ [text.program,normText.program], stops d.body ∧ d.body ≠ [] := by
  intro d hd
  simp at hd
  rcases hd with rfl|rfl <;> exact ⟨by decide +kernel,by intro h; cases h⟩

private theorem alone (hc : Contract C S [text.program,normText.program])
    (ha : S.Admits [text.program,normText.program]) (k : Fin S.launches.length) :
    Launches.Alone S.launches[k] := by
  obtain ⟨d,admits,_⟩ := ha.2.1 _ (List.getElem_mem k.isLt)
  obtain ⟨ends,ne⟩ := lines _ d
  have read : Exist.Cluster.Read S.launches[k.val].d := by
    simp at d
    rcases d with d|d
    · rw [d]; exact .of_text text.decoded
    · rw [d]; exact .of_text normText.decoded
  have base := Exist.basis_of_tiled read admits.tiles admits.even (hc.counts_one k)
    (hc.syncs_one k) (hc.elements k)
  refine ⟨basis_own base (hc.counts k) ?_,
    fun t => Env.ends (e := (Launches.own S.launches[k]).env t) ends (List.length_pos_iff.mpr ne),
    hc.memory ha k⟩
  intro p hp b m a sem o ds eq
  obtain ⟨pc,line⟩ := List.getElem?_of_mem hp
  have h := List.all_eq_true.mp ends (p,pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  obtain ⟨_,_⟩ := p
  cases eq
  exact (Bool.and_eq_true_iff.mp h).2

theorem runs_of_safe (hc : Contract C S [text.program,normText.program])
    (ha : S.Admits [text.program,normText.program]) (safe : S.prog.Safe) : Realizable S.prog :=
  Launches.realizable_of_safe ha (alone hc ha) (placed_maps ha) safe

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.runs_of_safe
