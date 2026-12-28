import Proofs.Kit.LemLast

/-! # Object values from initial writes with a host mapping

The allocator lemma in Kit assumes the identity host mapping. Here
the explicit causality of the writes suffices even under aliases. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat
open Exec

theorem initial_object {I : Ids} {E : Type} {G : Exec I E} {r : E} {v : Val}
    (h : G.Admitted) (hr : G.Reads r) (hi : ¬G.IsInit r) (hl : ∃ l, G.In r l)
    (hv : v.obj) (init : ∀ {y l}, G.IsInit y → G.In y l → G.In r l → G.wv y = v)
    (after : ∀ {y l}, G.Writes y → ¬G.IsInit y → G.In y l → G.In r l → y ≠ r → G.Cause r y) :
    G.rv r = v := by
  have value {y l} (rf : G.rf y l r) : G.wv y=v := by
    obtain ⟨_,_,hy,hr'⟩ := h.wf.rf_wf _ _ _ rf
    exact init (LemLast.reads_init h rf hi (fun _ hw hw' ni => after hw ni hw' hr')) hy hr'
  obtain ⟨l,mem⟩ := hl
  obtain ⟨_,rf⟩ := h.wf.rf_total _ l hr mem
  have ret := h.wf.rv_wf _ hr
  obtain ⟨_,_,src,eq⟩ := ret.object_source (ret.obj_of rf (by rw [value rf];exact hv))
  exact eq.symm.trans (value src)

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat
