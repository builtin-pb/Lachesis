import Kernels.SpeculativeTree.History
import Kernels.SpeculativeTree.Sizes

/-! # Decompose the physical thread id on each of the three grids -/
namespace Lachesis.SpeculativeTree.History
open Front
variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls) {κ : Fin S.launches.length}

include H

theorem stage (κ : Fin S.launches.length) : ds[κ.val%3]? = some S.launches[κ].d :=
  (H.stream.at_index κ.isLt).2.2.2.2.2.2.2.2

theorem walk_shape (h : κ.val % 3 = 0) :
    let x := calls (κ.val / 3)
    let k := S.launches[κ].ℓ
    k.grid = ((x.size+31)/32,1,1) ∧ k.block = (32,1,1) ∧ k.dyn = 0 ∧ k.args = x.walkArgs := by
  obtain ⟨_, a, b, c, ha, _, _, _, call⟩ := H.stream.2 _ (H.stream.index κ.isLt)
  rw [show 3*(κ.val/3) = κ.val by omega, List.getElem?_eq_getElem κ.isLt, Option.some.injEq] at ha
  subst a
  exact call.walk

theorem chunk_shape (h : κ.val % 3 = 1) :
    let x := calls (κ.val / 3)
    let k := S.launches[κ].ℓ
    k.grid = (x.chunks,x.size,1) ∧ k.block = (1024,1,1) ∧ k.dyn = 2080 ∧ k.args = x.chunkArgs := by
  obtain ⟨_, a, b, c, _, hb, _, _, call⟩ := H.stream.2 _ (H.stream.index κ.isLt)
  rw [show 3*(κ.val/3)+1 = κ.val by omega, List.getElem?_eq_getElem κ.isLt, Option.some.injEq] at hb
  subst b
  exact call.chunk

theorem final_shape (h : κ.val % 3 = 2) :
    let x := calls (κ.val / 3)
    let k := S.launches[κ].ℓ
    k.grid = (x.size,1,1) ∧ k.block = (1024,1,1) ∧ k.dyn = 2080 ∧ k.args = x.finalArgs := by
  obtain ⟨_, a, b, c, _, _, hc, _, call⟩ := H.stream.2 _ (H.stream.index κ.isLt)
  rw [show 3*(κ.val/3)+2 = κ.val by omega, List.getElem?_eq_getElem κ.isLt, Option.some.injEq] at hc
  subst c
  exact call.final

theorem thread_lt (t : S.Thread) :
    let x := calls (t.1.val / 3)
    (t.1.val % 3 = 0 → t.2.1.val < (x.size+31)/32 ∧ t.2.2.val < 32) ∧
    (t.1.val % 3 = 1 → t.2.1.val < x.chunks*x.size ∧ t.2.2.val < 1024) ∧
    (t.1.val % 3 = 2 → t.2.1.val < x.size ∧ t.2.2.val < 1024) := by
  have hb : t.2.1.val < PTX.vol S.launches[t.1].ℓ.grid := t.2.1.isLt
  have ht : t.2.2.val < PTX.vol S.launches[t.1].ℓ.block := t.2.2.isLt
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [(H.walk_shape h).1] at hb
    rw [(H.walk_shape h).2.1] at ht
    simpa [PTX.vol] using And.intro hb ht
  · rw [(H.chunk_shape h).1] at hb
    rw [(H.chunk_shape h).2.1] at ht
    simpa [PTX.vol] using And.intro hb ht
  · rw [(H.final_shape h).1] at hb
    rw [(H.final_shape h).2.1] at ht
    simpa [PTX.vol] using And.intro hb ht

end Lachesis.SpeculativeTree.History
