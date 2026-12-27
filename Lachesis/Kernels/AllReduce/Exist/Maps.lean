import Kernels.AllReduce.Exist.Host
import Proofs.Exist.Fit
import Proofs.Kit.Realizable.Units
import Proofs.Kit.Realizable.Front.Layout

/-! # Neither text uses tensor maps

The extra wait and branch at the entry of an overlapped launch also
name no map. All asynchronous copies are ordinary vector copies. -/

namespace Lachesis.AllReduce
open Front

private def unmapped (p : Guard Reg × Instr Reg) : Bool :=
  match p.2 with
  | .cpFenceProxy .. | .cpBulk .. => false
  | _ => true

set_option maxRecDepth 100000 in
private theorem plain_text : ∀ d ∈ [text.program,normText.program], d.body.all unmapped := by
  decide +kernel

theorem placed_maps {S : Launches} (ha : S.Admits [text.program,normText.program]) :
    Exist.PlacedMaps S.prog := by
  intro _ _ _ _ _ _ t s _
  obtain ⟨κ,c,u⟩ := t
  have hk := (ha.2.1 _ (List.getElem_mem κ.isLt)).1
  have check : (S.prog.env ⟨κ,c,u⟩).code.all unmapped := by
    simp only [Launches.prog]
    split
    · exact plain_text _ hk
    · simp only [startAfter,List.all_append]
      rw [Bool.and_eq_true]
      exact ⟨plain_text _ hk,rfl⟩
  constructor
  · intro g a b h
    exact Bool.false_ne_true (List.all_eq_true.mp check _ (List.mem_of_getElem? h))
  · intro r z hv unit hu
    exact Realizable.unit_no_map hv (fun _ _ _ _ _ _ _ _ _ h =>
      (Bool.false_ne_true (List.all_eq_true.mp check _ (List.mem_of_getElem? h))).elim) hu

theorem Contract.elements {S : Launches} {C : Calls}
    (hc : Contract C S [text.program,normText.program]) (k : Fin S.launches.length) :
    Realizable.Elements S.launches[k].ℓ := by
  rw [Realizable.Elements,(hc.call k).tensorMaps]
  simp

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.placed_maps
#print axioms Lachesis.AllReduce.Contract.elements
